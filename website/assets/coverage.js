const form = document.querySelector('#coverage-controls');
const search = document.querySelector('#coverage-search');
const order = document.querySelector('#coverage-sort');
const active = document.querySelector('#coverage-active');
const rows = [...document.querySelectorAll('[data-topic]')];
const table = document.querySelector('.coverage-table');
const tbody = table.tBodies[0];
const facets = [...form.querySelectorAll('[data-facet]')].map(element => ({
  element,
  name: element.dataset.facet,
  label: element.querySelector('legend').textContent.trim(),
  inputs: [...element.querySelectorAll('input[type="checkbox"]')],
}));
const ownedKeys = ['q', 'sort', ...facets.map(facet => facet.name)];
const sortNames = {
  relevance: 'relevance',
  importance: 'importance', name: 'name, A–Z',
  'name-desc': 'name, Z–A',
};
// Fold typographic variants for matching while retaining the original display text.
const fold = text => text.normalize('NFD').replace(/\p{Diacritic}/gu, '')
  .replace(/[‘’]/gu, "'").replace(/[\p{Dash_Punctuation}\u2212]/gu, '-')
  .toLowerCase().replace(/\s+/gu, ' ');
const fieldWeights = {title: 6, alias: 5, author: 5, reference: 4, declaration: 3, scope: 2, area: 1};
// Keep fields separate: a quoted phrase must not bridge unrelated pieces of metadata.
const records = new Map(rows.map(row => [row, {
  fields: [...row.querySelectorAll('[data-search-field]')].map(element => ({
    element, kind: element.dataset.searchField,
    text: element.textContent, value: fold(element.textContent),
  })),
  labels: [...row.querySelectorAll('.coverage-locations a')].map(element => ({
    element, kind: 'reference', text: element.textContent, value: fold(element.textContent),
  })),
  snippet: row.querySelector('.coverage-match'),
  highlightKey: '',
}]));

function occurrences(value, term) {
  const ranges = [];
  const blockNumber = /^\d+\.(?:\d+|ex\d+)$/u.test(term);
  let start = value.indexOf(term);
  while (start !== -1) {
    const end = start + term.length;
    // A block query such as 3.3 must not also mean 13.3 or 3.30.
    if (!blockNumber || !/[\p{L}\p{N}_.]/u.test(value[start - 1] ?? '') &&
        !/[\p{L}\p{N}_.]/u.test(value[end] ?? '')) ranges.push([start, end]);
    start = value.indexOf(term, start + 1);
  }
  return ranges;
}

function matchQuality(value, term) {
  if (value === term) return 3;
  const ranges = occurrences(value, term);
  if (ranges.some(([start, end]) =>
    !/[\p{L}\p{N}_]/u.test(value[start - 1] ?? '') &&
    !/[\p{L}\p{N}_]/u.test(value[end] ?? ''))) return 2;
  return ranges.length ? 1 : 0;
}

function relevance(record, positive) {
  if (!positive.length) return [0, 0, 0, 0, 0];
  const names = record.fields.filter(field => ['title', 'alias', 'author'].includes(field.kind));
  const phrase = positive.map(term => term.value).join(' ');
  const exact = names.some(field => field.value === phrase) ? 1 : 0;
  const nameCoverage = Math.max(0, ...names.map(field =>
    positive.every(term => matchQuality(field.value, term.value)) ?
      (field.kind === 'title' ? 2 : 1) : 0));
  const prefix = names.some(field => field.value.startsWith(phrase)) ? 1 : 0;
  const titleTerms = positive.filter(term =>
    matchQuality(names[0].value, term.value)).length;
  // Score each term once. A long list of declarations must not outweigh a topic name.
  const score = positive.reduce((sum, term) => sum + Math.max(0,
    ...[...record.fields, ...record.labels].map(field => {
      const quality = matchQuality(field.value, term.value);
      return quality ? 4 * fieldWeights[field.kind] + quality : 0;
    })), 0);
  return [exact, nameCoverage, prefix, titleTerms, score];
}

// Map normalized matches back to the original spelling (including accent marks).
function originalRanges(text, positive) {
  const starts = [], ends = [];
  let value = '', offset = 0;
  for (const character of text) {
    const next = offset + character.length;
    const normalized = fold(character);
    if (!normalized && ends.length) ends[ends.length - 1] = next;
    for (const unit of normalized) {
      if (unit === ' ' && value.endsWith(' ')) {
        ends[ends.length - 1] = next;
        continue;
      }
      value += unit;
      for (let i = 0; i < unit.length; i++) { starts.push(offset); ends.push(next); }
    }
    offset = next;
  }
  const ranges = positive.flatMap(term => occurrences(value, term.value)
    // Single letters should not light up every word containing them. Symbol
    // searches remain useful; this changes highlighting, not query matching.
    .filter(([start, end]) => !/^[\p{L}\p{N}_]$/u.test(term.value) ||
      !/[\p{L}\p{N}_]$/u.test(value.slice(0, start)) &&
      !/^[\p{L}\p{N}_]/u.test(value.slice(end)))
    .map(([start, end]) => [starts[start], ends[end - 1]]))
    .sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const merged = [];
  for (const range of ranges) {
    const previous = merged[merged.length - 1];
    if (previous && range[0] <= previous[1]) previous[1] = Math.max(previous[1], range[1]);
    else merged.push(range);
  }
  return merged;
}

function highlight(element, text, ranges) {
  const fragment = document.createDocumentFragment();
  let offset = 0;
  for (const [start, end] of ranges) {
    fragment.append(document.createTextNode(text.slice(offset, start)));
    const mark = document.createElement('mark');
    mark.textContent = text.slice(start, end);
    fragment.append(mark);
    offset = end;
  }
  fragment.append(document.createTextNode(text.slice(offset)));
  element.replaceChildren(fragment);
}

function highlightRecord(record, positive, key) {
  if (record.highlightKey === key) return;
  record.highlightKey = key;
  for (const field of [...record.fields, ...record.labels]) {
    const ranges = positive.some(term => matchQuality(field.value, term.value)) ?
      originalRanges(field.text, positive) : [];
    if (ranges.length || field.marked) highlight(field.element, field.text, ranges);
    field.marked = ranges.length > 0;
  }
  const visibleFields = [...record.fields.filter(field => ['title', 'area', 'author'].includes(field.kind)),
    ...record.labels];
  const unexplained = positive.filter(term =>
    !visibleFields.some(field => matchQuality(field.value, term.value)));
  const candidates = record.fields.filter(field => !['title', 'area', 'author'].includes(field.kind))
    .map(field => ({field, count: unexplained.filter(term => matchQuality(field.value, term.value)).length}))
    .filter(item => item.count)
    .map(item => ({...item, ranges: originalRanges(item.field.text, unexplained)}))
    .filter(item => item.ranges.length).sort((a, b) => b.count - a.count ||
      fieldWeights[b.field.kind] - fieldWeights[a.field.kind]);
  record.snippet.replaceChildren();
  record.snippet.hidden = !candidates.length;
  if (!candidates.length) return;
  const {field, ranges} = candidates[0];
  const first = ranges[0];
  const start = Math.max(0, first[0] - 35);
  const end = Math.min(field.text.length, Math.max(start + 150, first[1]));
  const excerpt = `${start ? '…' : ''}${field.text.slice(start, end)}${end < field.text.length ? '…' : ''}`;
  highlight(record.snippet, excerpt, originalRanges(excerpt, positive));
}

// A leading ASCII minus excludes a token; internal dashes remain searchable.
// Quotes group phrases, including an unfinished phrase while the reader types.
function terms(query) {
  const result = [];
  let index = 0;
  while (index < query.length) {
    while (/\s/u.test(query[index] ?? '') && index < query.length) index++;
    if (index === query.length) break;
    const excluded = query[index] === '-';
    if (excluded) index++;
    let text = '', quoted = false;
    while (index < query.length) {
      const character = query[index];
      if (character === '"') {
        quoted = !quoted;
        index++;
      } else if (character === '\\' && ['"', '\\'].includes(query[index + 1])) {
        text += query[index + 1];
        index += 2;
      } else if (!quoted && /\s/u.test(character)) {
        break;
      } else {
        text += character;
        index++;
      }
    }
    const value = fold(text).trim();
    if (value) result.push({value, excluded});
  }
  return result;
}

// Type has three states. An excluded type is a veto, not an empty selection.
function setTypeState(input, state) {
  input.dataset.state = state;
  input.checked = state === 'included';
  input.indeterminate = state === 'excluded';
  const next = {neutral: 'include', included: 'exclude', excluded: 'leave unrestricted'}[state];
  const label = `${input.dataset.label}: ${state === 'neutral' ? 'unrestricted' : state}. Activate to ${next}.`;
  input.setAttribute('aria-label', label);
  input.title = label;
}

function defaultTypeState(input) {
  return input.value === 'Reference' ? 'excluded' : 'neutral';
}

function readURL() {
  const params = new URLSearchParams(location.search);
  search.value = params.get('q') ?? '';
  const sort = params.get('sort');
  order.value = Object.hasOwn(sortNames, sort) ? sort : 'relevance';
  for (const facet of facets) {
    const selected = new Set(params.getAll(facet.name));
    if (facet.name === 'paper') {
      const explicit = selected.has('all') || facet.inputs.some(input =>
        selected.has(input.value) || selected.has('!' + input.value));
      for (const input of facet.inputs) setTypeState(input,
        selected.has('!' + input.value) ? 'excluded' :
        selected.has(input.value) ? 'included' :
        explicit ? 'neutral' : defaultTypeState(input));
    } else {
      for (const input of facet.inputs) input.checked = selected.has(input.value);
    }
  }
}

function writeURL(selected, excluded) {
  const url = new URL(location.href);
  for (const key of ownedKeys) url.searchParams.delete(key);
  if (search.value.trim()) url.searchParams.set('q', search.value);
  for (const facet of facets) {
    if (facet.name === 'paper') {
      const isDefault = !selected.paper.length && excluded.length === 1 && excluded[0] === 'Reference';
      if (isDefault) continue;
      if (!selected.paper.length && !excluded.length) url.searchParams.append('paper', 'all');
      for (const value of selected.paper) url.searchParams.append('paper', value);
      for (const value of excluded) url.searchParams.append('paper', '!' + value);
    } else {
      for (const value of selected[facet.name]) url.searchParams.append(facet.name, value);
    }
  }
  if (order.value !== 'relevance') url.searchParams.set('sort', order.value);
  history.replaceState(history.state, '', url);
}

function matchesOption(row, facet, value) {
  if (facet === 'paper')
    return row.dataset.status === value || row.dataset.types.split('|').includes(value);
  if (facet === 'category') return row.dataset.categories.split('|').includes(value);
  return row.dataset[facet] === value;
}

function closeFacets(except) {
  for (const facet of facets)
    if (facet.element !== except) facet.element.open = false;
}

function sizeFacet(facet) {
  if (!facet.element.open || !['category', 'paper'].includes(facet.name)) return;
  const panel = facet.element.querySelector('.coverage-options');
  const bounds = panel.getBoundingClientRect();
  const labels = [...panel.querySelectorAll('label')];
  if (!bounds.height || labels.length < 9) return;
  const limit = Math.min(window.innerHeight * .55, window.innerHeight - bounds.top - 12);
  const border = parseFloat(getComputedStyle(panel).borderBottomWidth) || 0;
  // End halfway through an option, including when earlier labels wrap.
  const heights = labels.slice(0, 9).map(label => {
    const row = label.getBoundingClientRect();
    return row.top - bounds.top + panel.scrollTop + row.height / 2 + border;
  });
  const height = heights.filter(value => value <= limit).at(-1);
  if (height) panel.style.maxHeight = `${height}px`;
}

function revealHash() {
  let id;
  try { id = decodeURIComponent(location.hash.slice(1)); } catch { return; }
  const row = document.getElementById(id);
  if (row?.matches('[data-topic]') && !row.hidden) row.querySelector('details').open = true;
}

function update() {
  const selected = Object.fromEntries(facets.map(facet =>
    [facet.name, facet.inputs.filter(input => input.checked).map(input => input.value)]));
  const excluded = facets.find(facet => facet.name === 'paper').inputs
    .filter(input => input.indeterminate).map(input => input.value);
  const query = terms(search.value);
  const positive = query.filter(term => !term.excluded);
  const matchingQuery = rows.filter(row => {
    const record = records.get(row);
    return query.every(term => [...record.fields, ...record.labels]
      .some(field => matchQuality(field.value, term.value)) !== term.excluded);
  });
  const matchesFacets = (row, except) => facets.every(facet => facet.name === except ||
    (facet.name !== 'paper' || !excluded.some(value => matchesOption(row, 'paper', value))) &&
    (!selected[facet.name].length || selected[facet.name].some(value =>
      matchesOption(row, facet.name, value))));
  const visible = new Set(matchingQuery.filter(row => matchesFacets(row)));
  const highlightKey = positive.length ? JSON.stringify(positive.map(term => term.value)) : '';
  for (const row of rows) {
    row.hidden = !visible.has(row);
    const record = records.get(row);
    if (!row.hidden) highlightRecord(record, positive, highlightKey);
    else if (record.highlightKey) highlightRecord(record, [], '');
  }

  for (const facet of facets) {
    const candidates = matchingQuery.filter(row => matchesFacets(row, facet.name));
    const badge = facet.element.querySelector('[data-selected-count]');
    const countSelected = selected[facet.name].length;
    const countExcluded = facet.name === 'paper' ? excluded.length : 0;
    badge.textContent = countExcluded ? `(${[countSelected ? '+' + countSelected : '', '−' + countExcluded].filter(Boolean).join(', ')})` : countSelected ? `(${countSelected})` : '';
    badge.title = `${countSelected} included; ${countExcluded} excluded`;
    badge.hidden = !countSelected && !countExcluded;
    for (const input of facet.inputs) {
      const count = candidates.filter(row => matchesOption(row, facet.name, input.value)).length;
      input.closest('label').querySelector('[data-option-count]').textContent = String(count);
      input.disabled = count === 0 && !input.checked && !input.indeterminate;
    }
  }

  active.replaceChildren();
  for (const facet of facets) {
    for (const input of facet.inputs.filter(input => input.checked || input.indeterminate)) {
      const button = document.createElement('button');
      button.type = 'button';
      button.className = 'coverage-chip';
      button.dataset.filter = facet.name;
      button.dataset.value = input.value;
      const excluded = input.indeterminate;
      button.classList.toggle('coverage-chip-excluded', excluded);
      button.textContent = `${excluded ? 'Exclude ' : ''}${input.dataset.label} ×`;
      button.setAttribute('aria-label', `${excluded ? 'Remove exclusion' : 'Remove ' + facet.label}: ${input.dataset.label}`);
      active.append(button);
    }
  }
  active.hidden = !active.childElementCount;

  const scores = new Map(matchingQuery.map(row => [row, relevance(records.get(row), positive)]));
  const byName = (a, b) => a.dataset.title.localeCompare(b.dataset.title) || a.id.localeCompare(b.id);
  const sorted = [...rows].sort((a, b) => {
    if (order.value === 'relevance') {
      const left = scores.get(a) ?? [0, 0, 0, 0, 0], right = scores.get(b) ?? [0, 0, 0, 0, 0];
      for (let i = 0; i < left.length; i++) if (left[i] !== right[i]) return right[i] - left[i];
    }
    if (['relevance', 'importance'].includes(order.value))
      return Number(b.dataset.importance) - Number(a.dataset.importance) || byName(a, b);
    return order.value === 'name-desc' ? byName(b, a) : byName(a, b);
  });
  tbody.append(...sorted);
  const sort = order.value === 'relevance' && !positive.length ? 'importance' : order.value;
  table.caption.textContent = `Classical mechanics coverage, ordered by ${sortNames[sort]}`;
  const topicCount = rows.filter(row => row.dataset.kind === 'topic').length;
  const referenceCount = rows.length - topicCount;
  const shownTopics = [...visible].filter(row => row.dataset.kind === 'topic').length;
  const shownReferences = visible.size - shownTopics;
  const referenceMode = selected.paper.includes('Reference') || !excluded.includes('Reference');
  document.querySelector('#coverage-count').textContent = referenceMode ?
    `${shownTopics} of ${topicCount} topics · ${shownReferences} of ${referenceCount} references` :
    `${shownTopics} of ${topicCount} topics`;
  document.querySelector('#coverage-empty').hidden = visible.size !== 0;
  table.hidden = visible.size === 0;
  writeURL(selected, excluded);
  revealHash();
}

form.addEventListener('submit', event => event.preventDefault());
form.addEventListener('click', event => {
  const input = event.target.closest('input[name="paper"]');
  if (!input) return;
  const next = {neutral: 'included', included: 'excluded', excluded: 'neutral'}[input.dataset.state];
  // Native preactivation precedes click; replace it without triggering rollback.
  setTypeState(input, next);
  update();
});
form.addEventListener('input', update);
form.addEventListener('change', event => {
  // Search already updates on input; its blur must not replace a pressed chip.
  if (event.target !== search) update();
});
form.addEventListener('reset', event => {
  event.preventDefault();
  search.value = '';
  order.value = 'relevance';
  for (const facet of facets)
    for (const input of facet.inputs) {
      if (facet.name === 'paper') setTypeState(input, defaultTypeState(input));
      else input.checked = false;
    }
  closeFacets();
  update();
});
active.addEventListener('click', event => {
  const button = event.target.closest('button[data-filter][data-value]');
  if (!button || !active.contains(button)) return;
  const index = [...active.children].indexOf(button);
  const facet = facets.find(item => item.name === button.dataset.filter);
  const input = facet?.inputs.find(item => item.value === button.dataset.value);
  if (!input) return;
  if (facet.name === 'paper') setTypeState(input, 'neutral');
  else input.checked = false;
  update();
  (active.children[index] ?? active.lastElementChild ?? search).focus();
});
for (const facet of facets) {
  facet.element.addEventListener('toggle', () => {
    if (facet.element.open) {
      closeFacets(facet.element);
      sizeFacet(facet);
    }
  });
}
window.addEventListener('resize', () => facets.forEach(sizeFacet));
document.addEventListener('click', event => {
  for (const facet of facets)
    if (!facet.element.contains(event.target)) facet.element.open = false;
});
document.addEventListener('keydown', event => {
  if (event.key !== 'Escape') return;
  const open = facets.find(facet => facet.element.open);
  if (!open) return;
  event.preventDefault();
  closeFacets();
  open.element.querySelector('summary').focus();
});
window.addEventListener('popstate', () => { closeFacets(); readURL(); update(); });
window.addEventListener('hashchange', revealHash);
readURL();
update();
