# The blind tests

Fictional Italian agreements and procedures, half of them legal and half illegal, judged with the rules in this repository.
[The main README](../README.md) has the summary; this page has every score and what each test showed.

**Method.** The writers of the documents did not see the rules, and the matchers did not see the labels. The label of each document rests
on quoted articles. Every verdict names a theorem that Lean checks. A *right* verdict agrees with the label, a *wrong* one contradicts it,
and *not covered* means that a rule is missing or that the text does not decide. The *strict count* also drops verdicts for which
the matcher had to supply a fact or bridge a gap.

The first two tests of agreements are on the same 25 topics of private, labour, company and public contracts, the third on 25 others, the
fourth half on those 25, half on 25 more.

| Test | right | wrong | not covered |
|---|---|---|---|
| First (`tests/agreements`) | 34 | 2 | 64 |
| Second, after the gaps were filled (`tests/agreements/second`) | 83 | 0 | 17 |
| Second, strict count | 81 | 0 | 19 |
| Third, on topics without prepared rules (`tests/agreements/third`) | 20 | 0 | 80 |
| Third, strict count | 10 | 0 | 90 |
| Fourth (`tests/agreements/fourth`), 50 on the topics of the third, rules written since | 45 | 0 | 5 |
| The same, strict count | 39 | 0 | 11 |
| Fourth, 50 on 25 further topics without prepared rules | 11 | 0 | 39 |
| The same, strict count | 7 | 0 | 43 |
| 100 procedures of investment banks with their clients, no prepared rules (`tests/procedures`) | 10 | 0 | 90 |
| The same, strict count | 5 | 0 | 95 |
| The same 100 after rules on investment clients were written (`tests/procedures/repeat`) | 90 | 0 | 10 |
| The same, strict count | 57 | 0 | 43 |
| 60 new procedures, sealed before those rules were finished (`tests/procedures/second`) | 49 | 0 | 11 |
| The same, strict count | 29 | 0 | 31 |
| 100 agreements and procedures from every field, with complex faults (`tests/diverse`) | 30 | 0 | 70 |
| The same, strict count | 20 | 0 | 80 |

- In the second test the strict count takes away two verdicts in which the matcher went beyond what the rules
  say. In 14 of the 81 the matcher also decided a point that the law leaves to a court or the text leaves open
  (field `assessed_by_matcher`).
- The 17 of the second test: for 15 a rule is missing, mostly of a special law (agricultural supplies,
  subcontracting, timeshare, cash payments, cultural goods, fair pay of professionals); in 2 the model says
  that the text does not decide.
- The 15 missing rules were added after the second test. The rules are filled in by topic, and the third test
  shows what that means: on other topics the model decides one agreement in five, and one in ten if every rule
  that matters must be there.
- The fourth test says the same with new agreements. Where rules were written, the model decides nine in ten
  (39 of 50 by the strict count); on topics that nobody prepared (weapons, pharmacies, taxis, pension funds,
  beaches, private guards), about one in five. That is about the share of the third test, before 39 modules
  were added: a result on prepared topics says nothing about Italian law as a whole.
- Of the 5 prepared cases without an answer, 4 got their rule after the test (support of a union by the
  employer, cameras at work, fees for finding a job, fuel stations). The fifth needs the greatest land credit
  in relation to the value of the property, which the Bank of Italy sets and the acts do not contain. These
  additions have not had a second reading or a new blind test.
- The investment procedures (50 legal, 50 illegal, made in the same way) show a field without rules: the act on finance (D.Lgs. 58/1998)
  was then modelled only for takeover bids, shareholders' agreements and market abuse fines, the act on money laundering only for cash and
  accounts. The rules of Consob, the Bank of Italy and the European Union, which decide much in practice, are not in the sources, and
  no procedure turns on them. The test found one wrong rule: a clause letting a creditor keep pledged securities was void
  for every debtor, although D.Lgs. 170/2004 allows it between a bank and a company. Corrected after the scoring.
- After 24 modules on investment clients were written from the official texts, the same procedures and 60 new ones were matched blind. Of the
  illegal ones the model found 46 of 50 and, in the new set, 25 of 30 (6 of 50 before), each at the step and for the reason of the key;
  no legal one was called illegal. The old 100 had shown which acts to add, so the 60 are the fairer test. "Legal" is weaker:
  in the new set only 4 of 24 such verdicts hold without a fact or a judgement supplied by the matcher. The rules missing in these two runs
  were written afterwards (8 modules) and have had a second reading but no new blind test.
- The diverse test asks for faults that show only when two rules are put together, or by a calculation or a chain of dates. The model found
  22 of 50, each at the right clause and for the right reason, 20 of them by the strict count; it cleared 8 of 50 legal ones, none by the
  strict count. Nothing was wrong. For the other 28 faults a rule that decides is missing. Without the 19 labels that the authors
  doubted: 19 of 43 illegal and 7 of 38 legal ones.
- Writers, matchers and the author of the rules were instances of one language model, and the matchers' own
  opinion agreed with the label in all 100 cases of the second test and in 98 of the third and of the fourth.
  An error that they share would not show, and knowing the law may have helped a matcher to choose the facts.
  No jurist has checked the labels. The test measures coverage better than correctness.

    python3 -I scripts/check_agreements.py      # the scores; Lean checks the theorem behind each verdict
