import Rule30.ForwardLoomBobbinTap

/-! On a single orbit the read, enable pulse and appendant bits
agree with the queue at every ordinary tag step. The source
updates below are valid also after the queue has become empty. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Holly.Home.Nine
open HiddenTile.Holly.Home.Nine.Seven (Tap raw sample)
open HiddenTile.Ivy.Fifo (Word line takeOne table tick)

def input (x : Row) (d k : Nat) (r : Fin 5) :=
  raw (run x (stride*k)) (readAt (final d k) r)
def enable (x : Row) (d k : Nat) (r : Fin 5) :=
  raw (run x (stride*k)) (strobeAt (final d k) r)
def output (x : Row) (d k : Nat) (r s : Fin 5) :=
  raw (run x (stride*k)) (writeAt (final d k) r s)
def write (x : Row) (d k : Nat) (r : Fin 5) : Word :=
  payload (enable x d k r) r

variable {x : Row} {d : Nat} {i : Mode}

theorem Ready.sample (g : Ready x d i) (k : Nat) (p : Tap) (l : Bounds p) :
    raw (run x (stride*k)) p=Seven.sample (code (track d i k)) p := by
  have a := (g.after k).ready
  rw [probe] at a
  exact capture a p l

theorem Ready.contacts (g : Ready x d i) (k : Nat) (r : Fin 5) :
    input x d k r=tip (line source (seed d i) (5*k+r.val)) ∧
    enable x d k r=input x d k r := by
  obtain ⟨a,b,_⟩ := bounds (final d k) r
  obtain ⟨u,v⟩ := inputs (final d k) (track d i k) r
  rw [input,enable,g.sample k _ a,g.sample k _ b,u,v,reading]
  exact ⟨rfl,rfl⟩

theorem Ready.appendant (g : Ready x d i) (k : Nat) (r s : Fin 5) :
    output x d k r s=(write x d k r)[s.val]?.getD false := by
  obtain ⟨_,b,c⟩ := bounds (final d k) r
  rw [output,g.sample k _ (c s),outputs,write,enable,g.sample k _ b,(inputs _ _ _).2]

theorem Ready.update (g : Ready x d i) (k : Nat) (r : Fin 5) :
    line source (seed d i) (5*k+r.val+1)=
      (line source (seed d i) (5*k+r.val)).tail ++ write x d k r := by
  rw [HiddenTile.Ivy.Fifo.tick,write,(g.contacts k r).2,(g.contacts k r).1,payload,rules _ _ r.isLt]
  cases line source (seed d i) (5*k+r.val) with
  | nil => rfl
  | cons b v => cases b <;> simp [takeOne,tip]

theorem Ready.present (g : Ready x d i) (k : Nat) (r : Fin 5) :
    run x (stride*k+1009) (-529)=true ↔ line source (seed d i) (5*k+r.val)≠[] := by
  have h := g.sample k (57,255) (by decide)
  rw [occupied,raw,←run_add] at h
  change run x (stride*k+1009) (-529)=decide (track d i k≠.e) at h
  rw [h,decide_eq_true_eq,ne_eq,ne_eq,empty]

theorem Ready.generation (g : Ready x d .x) (k : Nat) :
    let n := span d*(2*k)+pads d
    input x d n 1=true ∧ enable x d n 1=true ∧ write x d n 1=Y := by
  intro n
  have e : track d .x n=.x := by
    have a : ∀r,track d .x (span d*(2*r)+pads d)=.x := by
      intro r
      induction r with
      | zero =>
        rw [Nat.mul_zero,Nat.zero_add]
        exact early (by decide) (by unfold span;omega)
      | succ r ih =>
        rw [show span d*(2*(r+1))+pads d=
            span d+(span d+(span d*(2*r)+pads d)) by
          rw [show 2*(r+1)=2*r+2 by omega,Nat.mul_add];omega,Bobbin.lap,Bobbin.lap]
        exact ih
    exact a k
  have f : final d n=true := by
    rw [final,show n%span d=pads d by
      unfold n;rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by unfold span;omega)]]
    simp
  rw [write,(g.contacts n 1).2,(g.contacts n 1).1,reading,e,f]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin
