import Rule30.TrackQuorumPursuitWords

/-! With no periodicity assumption, three pairs remain unavoidable.
This is an exact classification through tick 2199. The remaining
pair 11 can be suppressed by a choice between sites zero and one. -/
namespace Rule30.TrackQuorum.Pursuit
open Header (reference)
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def Near (s : Nat → Int) := ∀t : Nat,64≤t → t<2200 → -4≤s t ∧ s t≤4

def Early (x : Row) (s : Nat → Int) (u v : Bool) :=
  ∃t : Nat,64≤t ∧ t+1<2200 ∧ run x t (s t)=u ∧ run x (t+1) (s (t+1))=v

variable {s : Nat → Int} {x : Row}

open Plan.Packed (ones ones_bit)

def snapshot : Nat → Nat
  | 0 => Scan.act Scan.start
  | t+1 => Scan.act (snapshot t)

theorem row (t : Nat) : Scan.RowAt (t+1) (snapshot t) := by
  induction t with
  | zero => exact Scan.origin.next
  | succ t ih => rw [snapshot];exact ih.next

def Flash (t : Nat) (b : Bool) :=
  ((snapshot t >>> (t-2)) &&& ones 9)=if b then ones 9 else 0

theorem flashes : Flash 1243 true ∧ Flash 1244 false ∧ Flash 1245 false ∧ Flash 1536 true := by
  unfold Flash
  decide +kernel

theorem forced (b : Band x) (p : Near s) {t : Nat} {u : Bool}
    (l : 64≤t) (h : t<2200) (a : Flash t u) : run x t (s t)=u := by
  have q := p t l h
  have f := congrArg (fun z : Nat => z.testBit (s t+4).toNat) a
  dsimp only at f
  rw [Nat.testBit_and,Nat.testBit_shiftRight,ones_bit,decide_eq_true (by omega),
    Bool.and_true] at f
  rw [b t h _ q.1 q.2,row t,Scan.cell,if_pos (by omega),
    show (s t+1+↑(t+1)).toNat=t-2+(s t+4).toNat by omega,f]
  cases u
  · simp
  rw [if_pos rfl,ones_bit,decide_eq_true (by omega)]

theorem unavoidable (b : Band x) (p : Near s) :
    Early x s false false ∧ Early x s true false ∧ Early x s false true := by
  obtain ⟨i,j,k,d⟩ := flashes
  have g := forced b p (by decide) (by decide) i
  have r := forced b p (by decide) (by decide) j
  have h := forced b p (by decide) (by decide) k
  have l := forced b p (by decide) (by decide) d
  refine ⟨⟨1244,by decide,by decide,r,h⟩,⟨1243,by decide,by decide,g,r⟩,?_⟩
  apply Classical.byContradiction
  intro bad
  have allLow (n : Nat) (a : 1245+n≤1536) :
      run x (1245+n) (s (1245+n))=false := by
    induction n with
    | zero => exact h
    | succ n ih =>
      exact Bool.eq_false_iff.mpr (fun e => bad ⟨1245+n,by omega,by omega,ih (by omega),e⟩)
  exact Bool.false_ne_true ((allLow 291 (by decide)).symm.trans l)

end Rule30.TrackQuorum.Pursuit
