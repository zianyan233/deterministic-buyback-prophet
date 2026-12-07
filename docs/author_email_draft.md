**Local draft**

**To** Farbod Ekbatani, Rad Niazadeh, Pranav Nuti, and Jan Vondrák

**Subject** The three-variable conjecture in *Prophet Inequalities with Cancellation Costs*

Dear Farbod, Rad, Pranav, and Jan,

I have written a follow-up to your STOC and EC papers. Your three-variable example is tight for known order for every fee strictly between zero and one. The step that let me keep the horizon at three was to condition on the first offer and use its two possible actions as the rows of a linear program for the middle law. After reducing the last law to three possible values, the remaining inequality factors as a square that vanishes at your proposed middle level.

Your sorting argument also gives a deterministic order-agnostic policy. After each arrival it evaluates the sorted Bernoulli representation of the remaining labeled priors from each of the two possible holdings. The better continuation guarantees your unrestricted ratio for every fee.

I would welcome your thoughts on the fixed-horizon proof, particularly the reduction on the last-law probability triangle in Section 3, and any references I should acknowledge for the deterministic construction. The preprint includes exact certificates and describes where its conclusions depend on your results.

Best,

Yuanhongde Wang
