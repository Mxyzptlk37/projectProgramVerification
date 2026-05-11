# Project 2: Table of contents

[[_TOC_]]

# Introduction

**IMPORTANT:**
In the homework we have mostly practiced with proving lemmas that are given by the teachers, and practiced less with providing your own definitions.
The project is different in that regard: an essential learning objective is to come up with your own definitions.
It is likely that the first versions of your definitions are wrong and you thus get stuck in proofs, so make sure you **come to the practical sessions** and ask the teachers for feedback!

**Groups:**
You should do the project in groups of 2 students.
Preferably, it is the same group as for [the first project](project1.v), but this is not necessary.

**Deliverables:**
To complete the Rocq project, you need to hand in (via Brightspace, before the deadline):

- A single Rocq file with your solution.
  In this file you can `Require Import` any file from the course repository (in particular, `library.v`, `proofmode.v`, `weekX.v`), the Rocq standard library, std++ or Iris.
- A single PDF file with your report.

**Report:**
The written report has to be 5 to 7 pages, should be in academic style (preferably typeset using LaTeX), written in English, and should include:

1. Student names, student numbers, and project title at the first page.
2. A small introduction with at least a description of the project you have chosen.
   You should not just copy the description from this document.
3. A description of the problems and design choices you have encountered during the project and how you have solved these.
   If you had multiple solutions or designs in mind, you should describe the trade-offs, and explain why you have picked the solution or design that you have used.
4. A conclusion containing at least your experience using Rocq (and, if applicable, Iris): what you did and did not like, what features you think are missing in Rocq or Iris, what would improve Rocq or Iris, etc.
5. A 1/2 page reflection section written by each student individually (so, 1 page in total).
   This section should describe:
   - which part(s) of the projects you have contributed to,
   - which part(s) of the project you found challenging and why,
   - a short reflection about the collaboration.
6. A declaration in which you state whether GenAI tools have been used or not.
   If GenAI tools have been used, you should specify exactly which tools you have used, which prompts you have given (detailed in an appendix), and what part of your code/text is GenAI output.

You should not include unnecessarily long excerpts of Rocq code in the report, but only use small code excerpts to support your text.

**Grading:**
The grade of the project is based on the following criteria:

1. _Difficulty_: Depending on the difficulty of your project, you can get a higher grade.
   If you only do the basic part of the project (unless you do the very difficult step-indexing project), your maximal grade is a **7**.
   You should do at least one extension if you want to be eligible for a grade that is higher than 7.
   (Note that doing a difficult project does not guarantee a high grade, you should also score well on the other criteria.)
2. _Correctness_: Whether the Rocq definitions and lemmas correctly model the problem at hand.
3. _Completeness_: Whether all lemmas are proven (i.e., no lemmas are omitted and no proofs are finished with `admit` or `Admitted`).
4. _Style_: Whether the Rocq code follows sensible style guidelines (consistent indentation, proper use of parentheses, sensible variable names, proper use of implicit arguments, documentation where needed, etc.).
5. _Effectiveness_: Whether the definitions and proofs are carried out effectively (no redundant proof steps, no use of the induction tactic for lemmas that can be proved without induction).
6. _Report_: Style, presentation, language and correctness of the report.

# Resources about Iris

If you plan to do a project that involves concurrency in Iris or Iris's HeapLang language (e.g., option 2/extension 4, or option 4), it is recommended to read the following resources:

- https://gitlab.mpi-sws.org/iris/tutorial-popl21 \
  A small tutorial about verifying concurrent programs in Iris
- https://iris-project.org/tutorial-material.html \
  The lecture notes on Iris. These lecture notes contain corresponding examples in Rocq.
- https://gitlab.mpi-sws.org/iris/iris/-/blob/master/docs/resource_algebras.md \
  The Iris documentation on how to setup your definitions for ghost state.
- https://gitlab.mpi-sws.org/iris/iris/-/blob/master/docs/heap_lang.md \
  The Iris documentation on HeapLang

# Project option 3: Programming languages with exceptions

_The goal of this project is to formalize the semantics of a language with ML/Java-style exceptions, and develop a separation logic for this language._

## Imports

You should import at least the following:

```
From pv Require Export week9.
```

## Description

Use the language from [week 10](rocq/week10.v) as a starting point, and extend it with the constructs `try .. catch` and `throw`:

```rocq
EThrow : expr -> expr
ETryCatch : expr -> expr -> expr
```

The intuitive semantics is that `throw` throws an exception, which bubbles up, and can be caught and handled using `try .. catch`.
Some examples:

- `try (10 == 10) catch (λ e, e == 2)` results in `true`.
- `try (throw 8) catch (λ e, e == 2)` results in `false`.
- `try (10 + throw 8) catch (λ e, e == 2)` results in `false`.
- `try (throw 2 + throw 8) catch (λ e, e == 2)` results in `true` because evaluation is right-to-left, so the first `throw` is executed first.
- `try (throw (throw 2)) catch (λ e, e == 2)` results in `true` because a `throw` can bubble up over another `throw`.
- `try ((try (throw 8; λ x, x) catch h1) x1) catch h2` results in the `throw` being handled by the inner handler `h1`.
- `try ((try (λ x, throw x) catch h1) x1) h2` results in the `throw` being handled by the outer handler `h2`.
- `let l = alloc 0 in try (l <- 10; throw 8) catch (λ e, e); !l` results in `10` because `throw` does not roll back modifications to the heap.
- `try (try (throw 2) catch (λ e, throw (e + 3))) (λ e, e)` results in `5` because the exception handler throws `2 + 3`.

## Big-step operational semantics

Extend the big-step semantics with rules for `throw` and `try .. catch`, and for bubbling up exceptions,
and show that the examples above are correctly handled by your semantics.
Think carefully how to modify the type of `big_step` to account for ordinary and exceptional return.
You should also think carefully about the pattern of the rules.
Once you figured out the pattern, you should be able to generalize it to all constructs of your language.
You will likely end up with many big-step rules (our solution contains about 35 rules in total).
Do not worry about the number of rules, you never need to do induction over the big-step semantics, and `eauto` is pretty good.

If you are unsure about the definition of your semantics, it might be good to write some unit tests (see [week 4](rocq/week4.v) how to do that).

## Separation logic

You need to modify the weakest precondition connective with an **exceptional postcondition** `EPhi`:

```rocq
Definition wp (e : expr) (Phi EPhi : val -> sepProp) : sepProp
```

The purpose of the two postconditions becomes most evident from the rules for "ordinary" and "exceptional" return.
In case of ordinary return, you have to establish the ordinary postcondition `Phi`:

```rocq
Lemma Val_wp Phi EPhi v :
  Phi v |~ wp (EVal v) Phi EPhi.
```

In case of a `throw`, you have to establish the exceptional postcondition:

```rocq
Lemma Throw_wp Phi EPhi e : (* Primitive rule *)
  wp e EPhi EPhi |~ wp (EThrow e) Phi EPhi.

Lemma Throw_Val_wp Phi EPhi v : (* Can be derived from [Val_wp] and [Throw_wp] *)
  EPhi v |~ wp (EThrow (EVal v)) Phi EPhi.
```

The rule for catching an exception is:

```rocq
Lemma TryCatch_wp Phi EPhi e1 e2 :
  wp e1 Phi (fun w => wp (EApp e2 (EVal w)) Phi EPhi)
  |~ wp (ETryCatch e1 e2) Phi EPhi.
```

This rule changes the exceptional postcondition to contain a weakest precondition for the handler.

## Proof rules

Prove the rules for `try .. catch` and `throw`.
You also need to adapt all other proof rules for weakest preconditions and reprove them.
Once you figured out the general pattern, most of the rules are relatively simple adaptation of the original rules, but some rules (e.g., the framing and context rule) require some more thoughts.

**You only need to adapt the WP rules, not the Hoare rules. You are of course allowed to do so to obtain additional confidence in your WP rules**

## Extensions

1. Most real-world languages have tagged exceptions, allowing one to `throw` exceptions with a tag (say, `IndexOutOfBoundsException`) and then only `catch` exceptions with a specific tag.
   Extend your language, big-step semantics, and separation logic with tagged exceptions.
2. Use your separation logic to verify a recursive program.
   For example, you can verify a program `f` that recursively goes through a linked list, and uses `throw` to jump out in an exceptional case (e.g., element not found, out of bounds, ..)
   Make sure that you also verify a program `g` that uses `f` and catches the exception.
3. Extend the linear semantic typing system in [week 12](rocq/week12.v).
   The crux of this part is to extend the typing judgment and function types to account for exceptions, and to come up with suitable typing rules for `try .. catch` and `throw`.

For the last two extensions, you need to adapt the [proofmode file](rocq/proofmode.v) so that you can use the Iris Proof Mode tactics.
In order to do that, we recommend you to talk to the teachers.

