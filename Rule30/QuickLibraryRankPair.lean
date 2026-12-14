import Rule30.QuickLibraryRankLoop

/-!
The two most recent selected writes reappear simultaneously on
their own rays. The next two ticks use OR and NAND. The older
write decides which tick can distinguish the newer value.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

structure Pair (x : Row) (r : Int) (a u v : Bool) : Prop where
  old : x (Seal.target r a)=u
  fresh : x (Seal.target r (!a))=v
  active : (x r || x (r+1))=true

def pairAt (p : Plan) (s : Keys) (a : Bool) := (recallAt p s (!a)).pairAt

variable {x : Row} {j r : Int} {n : Nat} {s : Keys} {p : Plan} {a u v : Bool}

theorem Loop.pair (g : Loop x j r n p s) (m : Nat) :
    let y := row x j r n m
    let z := row x j r n (m+1)
    let a := (input y r p).1
    Pair (moving z (pairAt p s a)) r a (result y r p) (result z r p) := by
  intro y z a
  have c : (input z r p).1=(!a) := (g.branch m).1.trans (g.branch m).2.1
  have old := g.old m
  change previous (input z r p) s.2.2.1 (polarity s (input z r p).1)=result y r p at old
  rw [c] at old
  have w := g.recalls (m+1) s.2.2.1 (polarity s (!a))
  change Recalls z r p s.2.2.1 (polarity s (!a)) at w
  dsimp only [Recalls] at w
  have e : result z r p=Seal.choose (!a) (data z r p.writeAt).1 := by
    rw [result,c]; rfl
  unfold input at old c
  rw [c,Bool.not_not,old] at w
  rw [e]
  exact ⟨(Seal.chosen _ _ _).trans w.2.2.2.1,
    (Seal.chosen _ _ _).trans w.2.2.2.2.1,w.2.2.2.2.2⟩

def scratch (x : Row) (r : Int) (t : Nat) := moving x t (r-3)

def change (x : Row) (r : Int) (t : Nat) := scratch x r t ^^ scratch x r (t+1)

theorem action (x : Row) (r : Int) (t : Nat) :
    change x r t=(moving x t (r-2) || moving x t (r-1)) := by
  rw [change,scratch,scratch,moving_step,show r-3+1=r-2 by omega,show r-3+2=r-1 by omega]
  simp

private theorem together (d c a h : Bool) (active : (a || h)=true) :
    ((d ^^ (c || a)) || (c ^^ (a || h)))=(!(c && d)) := by decide +revert +kernel

theorem Pair.compute (g : Pair x r a u v) :
    change x r 0=(u || v) ∧ change x r 1=(!(u && v)) := by
  rw [action,action,moving_zero,show 1=0+1 by rfl,moving_step,moving_step,moving_zero,
    show r-2+1=r-1 by omega,show r-2+2=r by omega,show r-1+1=r by omega,
    show r-1+2=r+1 by omega,together _ _ _ _ g.active]
  rw [←g.old,←g.fresh]
  cases a <;> simp [Seal.target,Bool.or_comm,Bool.and_comm]

theorem Pair.edit_fresh (g : Pair x r a u v) :
    Pair (Seal.edit x (Seal.target r (!a))) r a u (!v) := by
  have lo (a : Bool) : Seal.target r a<r := by unfold Seal.target; split <;> omega
  have diff : Seal.target r a≠Seal.target r (!a) := by cases a <;> simp [Seal.target]
  constructor
  · rw [Seal.edit,if_neg diff,g.old]
  · simp [Seal.edit,g.fresh]
  rw [Seal.edit,if_neg (by have := lo (!a); omega),Seal.edit,if_neg (by have := lo (!a); omega),g.active]

theorem Pair.read (g : Pair x r a u v) :
    let y := Seal.edit x (Seal.target r (!a))
    change x r u.toNat=(v ^^ u) ∧ change x r (!u).toNat=true ∧
    change y r u.toNat=(!change x r u.toNat) ∧
    change y r (!u).toNat=change x r (!u).toNat := by
  intro y
  have f : Pair y r a u (!v) := g.edit_fresh
  cases u <;> simp [g.compute.1,g.compute.2,f.compute.1,f.compute.2]

theorem Pair.add (g : Pair x r a u v) :
    scratch x r 1=(x (r-3) ^^ (u || v)) ∧
    scratch x r 2=(scratch x r 1 ^^ (!(u && v))) ∧
    scratch x r 2=(x (r-3) ^^ (u == v)) := by
  obtain ⟨e,f⟩ := g.compute
  unfold change at e f
  rw [scratch,moving_zero] at e
  have b (a b c u v : Bool) (h : (a ^^ b)=(u || v)) (z : (b ^^ c)=(!(u && v))) :
      b=(a ^^ (u || v)) ∧ c=(b ^^ (!(u && v))) ∧ c=(a ^^ (u == v)) := by
    decide +revert +kernel
  exact b _ _ _ _ _ e f

end Rule30.Quick.Seven.Library.Rank
