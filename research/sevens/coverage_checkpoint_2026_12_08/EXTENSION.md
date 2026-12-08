# Continuation after the core checkpoint

This extends the earlier checkpoint, with the same grid, mathematical
rules, cutoff, and software. Reference RESULT_EXTENSION.txt and
REMAINING_EXTENSION.txt for the latest exact count.

    cat chunks/extension_data.tar.gz.part-* > extension_data.tar.gz
    sha256sum -c SHA256_EXTENSION.txt
    tar -xzf extension_data.tar.gz
    python3 src/union_count.py data/baseline.log data/prior_accepted.log \
        data/accepted_this_round.log data/accepted_extension.log

The extension adds accepted rectangles and an updated exact complement
map. No Lean compilation or all-integer seven-term result is claimed.
