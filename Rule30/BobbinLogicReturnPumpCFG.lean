import Rule30.BobbinLogicReturnPumpResult

/-! Remove any normal-form assumption. A finite production table
may contain arbitrary terminal and variable strings, including
unit rules and empty words. A derivation expands the first variable
by its selected rule, then concatenates the rest. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

inductive Symbol (q : Nat) where
  | bit (x : Bool)
  | var (i : Fin q)

abbrev Form (q : Nat) := List (Symbol q)

structure CFG (q : Nat) where
  start : Fin q
  rules : List (Fin q × Form q)

namespace CFG
variable {q : Nat} (g : CFG q)

inductive Derives : Form q → Word → Prop
  | nil : Derives [] []
  | bit {b r x} (t : Derives r x) : Derives (.bit b :: r) (b::x)
  | rule {i u r x y} (a : (i,u)∈g.rules) (s : Derives u x) (t : Derives r y) :
      Derives (.var i :: r) (x++y)

def language (w : Word) := g.Derives [.var g.start] w

private def tails : Form q → List (Form q)
  | [] => [[]]
  | a::r => (a::r)::tails r

private theorem own (u : Form q) : u∈tails u := by cases u <;> simp [tails]

private theorem rest (a : Symbol q) (r u : Form q) (h : a::r∈tails u) :
    r∈tails u := by
  induction u with
  | nil => simp [tails] at h
  | cons b u ih =>
    rw [tails,List.mem_cons] at h ⊢
    rcases h with e|e
    · rw [(List.cons.inj e).2]
      exact .inr (own _)
    exact .inr (ih e)

/-- The nonterminals of the binary grammar name these finitely many
forms. The list is allowed to have duplicates. -/
def parts : List (Form q) :=
  [.var g.start] :: [.bit false] :: [.bit true] :: [] ::
  g.rules.flatMap (fun p => tails p.2)

private theorem member {i : Fin q} {u : Form q} (h : (i,u)∈g.rules) :
    u∈g.parts := by
  simp only [parts,List.mem_cons]
  exact .inr (.inr (.inr (.inr (List.mem_flatMap.mpr ⟨(i,u),h,own _⟩))))

private theorem tail {a : Symbol q} {r : Form q} (h : a::r∈g.parts) : r∈g.parts := by
  simp only [parts,List.mem_cons] at h ⊢
  rcases h with e|e|e|e|e
  · exact .inr (.inr (.inr (.inl (List.cons.inj e).2)))
  · exact .inr (.inr (.inr (.inl (List.cons.inj e).2)))
  · exact .inr (.inr (.inr (.inl (List.cons.inj e).2)))
  · contradiction
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp e
  exact .inr (.inr (.inr (.inr (List.mem_flatMap.mpr ⟨p,hp,rest _ _ _ he⟩))))

abbrev Index (g : CFG q) := Fin g.parts.length
def body (i : g.Index) := g.parts.get i

/-- It suffices to define the finite relations by their semantics.
A binary rule is available whenever it preserves derivability for
every choice of its two subtrees. -/
def normal : Grammar g.parts.length where
  root := ⟨0,by simp [parts]⟩
  letter i b := g.Derives (g.body i) [b]
  pair i j k := ∀x y, g.Derives (g.body j) x → g.Derives (g.body k) y →
    g.Derives (g.body i) (x++y)

variable {g} {i : g.Index} {w : Word}

theorem sound (h : Parses g.normal i w) : g.Derives (g.body i) w := by
  induction h with
  | leaf a => exact a
  | join a _ _ h₁ h₂ => exact a _ _ h₁ h₂

private theorem name {r : Form q} (h : r∈g.parts) : ∃j, g.body j=r :=
  List.mem_iff_get.mp h

/-- Induct on the derivation while allowing a caller to supply
a different enclosing label. If one side derives the empty word,
retain just the other subtree under that enclosing label. -/
private theorem build {r : Form q} (h : g.Derives r w) (m : r∈g.parts)
    (p : w≠[]) (f : ∀x, g.Derives r x → g.Derives (g.body i) x) :
    Parses g.normal i w := by
  induction h generalizing i with
  | nil => contradiction
  | @bit b r x h ih =>
    by_cases e : x=[]
    · subst x
      exact .leaf (f _ (.bit h))
    have mr := g.tail m
    have z : [Symbol.bit b]∈g.parts := by cases b <;> simp [parts]
    obtain ⟨j,hj⟩ := name z
    obtain ⟨k,hk⟩ := name mr
    have l : Parses g.normal j [b] := by
      apply Parses.leaf
      change g.Derives (g.body j) [b]
      rw [hj]
      exact .bit .nil
    have u := ih (i:=k) mr e (by rw [hk];exact fun _ d => d)
    apply Parses.join _ l u
    intro a y ha hy
    rw [hj] at ha
    rw [hk] at hy
    cases ha with
    | bit t =>
      cases t
      exact f _ (.bit hy)
  | @rule j u r x y a s t ih₁ ih₂ =>
    have mu := g.member a
    have mr := g.tail m
    by_cases e : x=[]
    · subst x
      exact ih₂ mr p (fun _ d => f _ (.rule a s d))
    by_cases k : y=[]
    · subst y
      rw [List.append_nil] at p ⊢
      apply ih₁ mu p
      intro v h
      have b := f _ (.rule a h t)
      rwa [List.append_nil] at b
    obtain ⟨l,hl⟩ := name mu
    obtain ⟨r',hr⟩ := name mr
    have lc := ih₁ (i:=l) mu e (by rw [hl];exact fun _ d => d)
    have rc := ih₂ (i:=r') mr k (by rw [hr];exact fun _ d => d)
    apply Parses.join _ lc rc
    intro v z hv hz
    rw [hl] at hv
    rw [hr] at hz
    exact f _ (.rule a hv hz)

theorem normal_form (g : CFG q) (w : Word) (p : w≠[]) :
    Parses g.normal g.normal.root w ↔ g.language w :=
  ⟨sound,fun h => build h (by simp [parts]) p (fun _ d => d)⟩

theorem impossible (g : CFG q) (b : Bool) :
    ¬∀w, w≠[] → (g.language w ↔ outcome b w) := by
  intro h
  exact separate b ⟨_,g.normal,fun w p => (normal_form g w p).trans (h w p)⟩

/-- Neither answer has any finite context-free grammar, even if
that grammar is allowed to ignore the empty input. -/
theorem neither (g : CFG q) :
    (¬∀w, w≠[] → (g.language w ↔ exhausts w)) ∧
    (¬∀w, w≠[] → (g.language w ↔ ¬exhausts w)) :=
  ⟨impossible g true,impossible g false⟩

end CFG
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
