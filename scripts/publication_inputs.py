"""Distinguish authored publication inputs from reproducible build products."""
from pathlib import Path
import re


GENERATED_INPUTS = {
    'output/pdf/aocm.pdf',
    'paper/validation.json',
    'formalization/status.json',
    'formalization/validation/last-run.json',
    'formalization/validation/axioms.json',
    'formalization/validation/architecture.json',
    'formalization/validation/comparator.json',
    'formalization/validation/palomar.json',
    'formalization/verso/source-manifest.json',
    'formalization/verso/AOCMVerso/Blueprint.lean',
    'formalization/verso/AOCMVerso/References.lean',
    'formalization/verso/AOCMVerso/Registry.lean',
    'coverage/generated/topics.json',
    'coverage/generated/references.json',
    'website/public/verification.json',
}
GENERATED_MODULE = re.compile(
    r'formalization/verso/AOCMVerso/'
    r'(?:Chapters/Chapter|Declarations/Formal)(?:[1-9][0-9]*|[A-Z]+)\.lean')


def is_generated_input(name):
    """Use a fixed output allowlist, never Git's current tracking state."""
    path = Path(name)
    return (not path.is_absolute() and '..' not in path.parts and
            (name in GENERATED_INPUTS or GENERATED_MODULE.fullmatch(name) is not None))


def is_generated_location(name):
    """Reserve output directories even when a new filename is not allowlisted."""
    return is_generated_input(name) or name.startswith((
        'output/', 'formalization/validation/', 'coverage/generated/',
        'formalization/verso/AOCMVerso/Chapters/',
        'formalization/verso/AOCMVerso/Declarations/',
        'website/dist/', 'website/reference/', 'website/public/data/',
        'website/public/output/', 'website/public/blueprint/',
        'website/public/documentation/',
    )) or (name.startswith('website/_data/') and name.endswith('.json'))


def partition_inputs(hashes):
    """Keep all input hashes while identifying which inputs belong to Git."""
    return {
        'authoredSourceHashes': {name: value for name, value in hashes.items()
                                 if not is_generated_input(name)},
        'generatedInputHashes': {name: value for name, value in hashes.items()
                                 if is_generated_input(name)},
    }


def validate_partition(manifest):
    """Reject omitted, overlapping, or misclassified provenance entries."""
    hashes = manifest.get('sourceHashes')
    if not isinstance(hashes, dict) or not hashes:
        raise ValueError('Missing source hashes in documentation manifest')
    expected = partition_inputs(hashes)
    for field, values in expected.items():
        if manifest.get(field) != values:
            raise ValueError(f'Invalid documentation input partition: {field}')
    if not expected['authoredSourceHashes']:
        raise ValueError('Missing authored sources in documentation manifest')
    return expected
