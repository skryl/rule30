import Rule30.QuickLibraryRankScan

/-!
The result of a selected write comes back to the same ray during
the following visit and is added after the new result. Two fixed
recall dates suffice on each branch at each address. Neither the
old nor the new record is used to schedule these additions.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

def row (x : Row) (j r : Int) (n m : Nat) := front (Courier.visit x n m) j r

def input (x : Row) (r : Int) (p : Plan) := (data x r p.loadAt).1

def saved (x : Row) (r : Int) (p : Plan) := (data x r p.writeAt).1

def result (x : Row) (r : Int) (p : Plan) :=
  Seal.choose (input x r p).1 (saved x r p)

def recallAt (p : Plan) (s : Keys) (a : Bool) := p.recall a s.2.2.1 (polarity s a)

structure Loop (x : Row) (j r : Int) (n : Nat) (p : Plan) (s : Keys) : Prop where
  writes : ∀ m, Writes (row x j r n m) r (residue j r) p
  recalls : ∀ m g k, Recalls (row x j r n m) r p g k
  shift : ∀ m, input (row x j r n (m+1)) r p=Seal.map true s (input (row x j r n m) r p)
  restore : ∀ m, input (row x j r n (m+4)) r p=input (row x j r n m) r p

variable {x y : Row} {j r : Int} {i l b : Bool} {n t : Nat} {s h : Keys} {p : Plan}

theorem loop (v : Memory x j r i l b n t h) :
    ∃ s, Loop x j r n (datesFor j r i l b) s := by
  let f := datesFor j r i l b
  obtain ⟨s,g⟩ := v.recover (contact j r+f.loadAt)
  refine ⟨s,fun m => (read (v.again m) v.far).1,
    fun m => (read (v.again m) v.far).2,fun m => ?_,fun m => ?_⟩
  · simpa only [row,input,front,data,atDate,←moving_add,f] using (g m).1
  simpa only [row,input,front,data,atDate,←moving_add,f] using (g m).2.2

theorem Loop.issue (g : Loop x j r n p s) (m : Nat) :
    let y := row x j r n m
    let a := input y r p
    let v := (data y r p.addAt).2
    a.1=flag (Courier.visit x n m) j r ∧
    saved y r p=Seal.flip a ∧
    v=((data y r p.writeAt).2 ^^ result y r p ^^ p.sign) ∧
    edited y r p.writeAt p.addAt a.1=(!v) ∧
    edited y r p.writeAt p.addAt (!a.1)=v := g.writes m

theorem Loop.branch (g : Loop x j r n p s) (m : Nat) :
    let y := row x j r n m
    let a := input y r p
    let w := saved y r p
    let z := row x j r n (m+1)
    (input z r p).1=w.1 ∧ w.1=(!a.1) ∧
    w.2.1=(a.2.1 ^^ (!a.1)) ∧ w.2.2=(a.2.2 ^^ a.1) := by
  dsimp only
  rw [g.shift,(g.issue m).2.1]
  simp [Seal.map,Seal.flip]

theorem Loop.old (g : Loop x j r n p s) (m : Nat) :
    let y := row x j r n m
    let z := row x j r n (m+1)
    let a := (input z r p).1
    previous (input z r p) s.2.2.1 (polarity s a)=result y r p := by
  dsimp only [result]
  rw [g.shift,reconnect,←(g.issue m).2.1]

theorem Loop.reuse (g : Loop x j r n p s) (m : Nat) :
    let y := row x j r n m
    let z := row x j r n (m+1)
    let a := (input y r p).1
    let f := recallAt p s (!a)
    let e := (data z r f.add).2
    moving z f.see (Seal.target r a)=result y r p ∧
    e=((data z r p.addAt).2 ^^ result y r p ^^ f.sign) ∧
    e=(((data z r p.writeAt).2 ^^ result z r p ^^ p.sign) ^^ result y r p ^^ f.sign) ∧
    edited z r f.see f.add a=(!e) := by
  intro y z a f e
  have c : (input z r p).1=(!a) := (g.branch m).1.trans (g.branch m).2.1
  have old := g.old m
  change previous (input z r p) s.2.2.1 (polarity s (input z r p).1)=result y r p at old
  rw [c] at old
  have w := g.recalls (m+1) s.2.2.1 (polarity s (!a))
  change Recalls z r p s.2.2.1 (polarity s (!a)) at w
  dsimp only [Recalls] at w
  unfold input at old c
  rw [c,Bool.not_not,old] at w
  have b₀ : Seal.choose a (data z r f.see).1=result y r p := w.1
  have b₁ : e=((data z r p.addAt).2 ^^ result y r p ^^ f.sign) := w.2.1
  have b₂ : (data z r p.addAt).2=((data z r p.writeAt).2 ^^ result z r p ^^ p.sign) :=
    (g.issue (m+1)).2.2.1
  exact ⟨(Seal.chosen _ _ _).trans b₀,b₁,by rw [←b₂,b₁],w.2.2.1⟩

end Rule30.Quick.Seven.Library.Rank
