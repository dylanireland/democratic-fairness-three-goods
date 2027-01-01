# Two groups, three wanted goods: five sixths can always be satisfied

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

Two groups of people divide a set of things. Every thing goes to one of the groups, and all its members can use it. Each person
names three things and is satisfied if the group gets at least one of them. How many people can be satisfied in both groups at
the same time?

E. Segal-Halevi and W. Suksompong [1] proved that at least 7/9 of each group can always be satisfied. The paper in this
repository, [paper.tex](paper.tex), proves that 5/6 is always possible. An example shows that no number above 6/7 is possible. What
the best number is between 5/6 and 6/7 is open.

The case in which everybody names two things is in a companion paper, "Two groups, two wanted goods: two thirds can always be
satisfied". There the best number is 2/3.

The paper is on Hexagon: [hexagon:2612.07605](https://hexagonmath.org/2612.07605).

## An example, and why not more than 6/7

The flats North and South share seven things: an atlas, a bike, a chess set, a drum, an easel, a frisbee and a guitar. Each flat
has seven tenants, and in both flats the seven wishes are these:

| | | |
| --- | --- | --- |
| atlas, bike, chess set | bike, drum, frisbee | chess set, drum, guitar |
| atlas, drum, easel | bike, easel, guitar | chess set, easel, frisbee |
| atlas, frisbee, guitar | | |

Give the atlas, the bike and the drum to North and the other four things to South. In South everybody is satisfied, in North only
the tenant with the last wish of the third column gets nothing.

Nobody can do better. One of the flats gets at most three things. If they are the three things of a wish, the tenant of the other
flat with this wish gets nothing. If not, they occur in at most six of the seven wishes: every thing is in three wishes, and any
two things are together in exactly one. So a tenant of this flat gets nothing.

## The results

- For any number of things, any numbers of people and any wishes there is a division with which at least 5/6 of each group are
  satisfied. This proof rests on a computation, see below.
- With a short proof by hand: 4/5 is always possible.
- With a short proof by hand: 6/7 is possible if there are at most eight things, or if no thing is wanted by more than a seventh
  of the people in both groups.
- If everybody names c things, Segal-Halevi and Suksompong proved the share 1 - 2/(2^c + 1). The paper has a larger share for every
  c from 3 on, by hand, for example 0.8997 instead of 0.8824 for c = 4.

## The idea of the proof

- Give some things away and leave the others to the toss of a coin. For each group this gives an expected share of people who get
  nothing. If both expected shares are small, let the groups choose the remaining things in turn, always the thing that matters
  most at the moment. This is the protocol of [1] and an argument of Erdos and Selfridge [2].
- If this does not lead to a good division, there is a thing that matters much for both groups. Give it a name, decide who gets it, and
  begin again.
- After at most five such things all cases end in a contradiction. The list has 41 steps and 108 final cases. In each final case a
  sum of at most 30 inequalities is impossible.

## What rests on a computation

The list of cases was found by a computer and is in [certificate.json](certificate.json). The paper writes out the beginning and one
final case as an example. The others are checked only by the two programs here, in exact arithmetic.

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes a few seconds. The last line has to be CONFIRMED. The program goes
through the list of cases. Then it changes the list in 258 ways, for example by leaving out a case, and confirms that every changed list
is rejected.

    python3 second_check.py

This takes about ten seconds and shares no code with the first program. It checks the same list in a different way, rejects 290 other changed lists, and tests the
lemmas of the paper on small examples.

### The file certificate.json

A step looks like `{"state":"QP-","light":32,"cases":{...}}`. The letters say where the things with a name are: with the first group (P),
with the second group (Q) or undecided (-). Every thing without a name goes to the first group with probability light/64. The cases are

- `"B"` and `"R"`: the expected share of the second or of the first group is too large;
- `"1"`, `"2"`, ... and `"new"`: this undecided thing matters most for the second group and is too important for both groups;
- `"new, B twice"` and `"new, R twice"`: the two cases of Lemma 4.2.

A final case is a list of conditions, each with a multiplier in front: `[4,"case",2,1]` is 4 times the first condition of the case chosen
at step 2, `[81,"mean","P",20]` is 81 times the condition that the two expected shares for this state have a sum that is large
enough, and `[2,"largest",1,4]` is twice the condition that thing 4 did not matter more than the thing chosen at step 1.

## What is still open

- Is 6/7 the best number for three wanted things? A later preprint of Z. Meng gives 6/7 if at most 13 different triples are wanted
  ([hexagon:2612.08543](https://hexagonmath.org/2612.08543)).
- Is 1 - 1/2^c the best number if everybody names c things and c is at least 4? No larger number is possible [1]. A later
  preprint of Z. Meng gives 1 - 1.5/2^c for every c from 4 on, which is better than the share here, and comes closer to 1 - 1/2^c
  for large c ([hexagon:2612.08991](https://hexagonmath.org/2612.08991)).

We have not checked the proofs in these two preprints.

## Earlier work

- Segal-Halevi and Suksompong [1] introduced the question and proved the share 1 - 2/(2^c + 1) and the upper bound 1 - 1/2^c.
- If only a bounded number of people want the same thing and the groups are large, a share close to 1 - 1/2^c also follows from
  Theorem 5 of B. Bollobas and A. D. Scott, [Judicious partitions of bounded-degree graphs](https://doi.org/10.1002/jgt.10174),
  *Journal of Graph Theory* 46 (2004), 131-143.
- How the work was made is stated in the Acknowledgments of the paper.

1. E. Segal-Halevi and W. Suksompong, [Democratic fair allocation of indivisible goods](https://arxiv.org/abs/1709.02564),
   *Artificial Intelligence* 277 (2019), 103167. Theorem 3.17 and Proposition 3.3 in version 7 on arXiv.
2. P. Erdos and J. L. Selfridge, [On a combinatorial game](https://doi.org/10.1016/0097-3165(73)90005-8), *Journal of Combinatorial
   Theory, Series A* 14 (1973), 298-301.

## License and citation

Programs and data: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and [LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this
work, use [CITATION.cff](CITATION.cff) or the "Cite this repository" button on GitHub.
