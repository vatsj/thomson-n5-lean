import ThomsonN5.Solution
/-! Axiom check for the two theorems. Expected: each depends only on
    `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms ThomsonN5.thomson_five
#print axioms ThomsonN5.thomson_five_unique
#check @ThomsonN5.thomson_five
#check @ThomsonN5.thomson_five_unique
