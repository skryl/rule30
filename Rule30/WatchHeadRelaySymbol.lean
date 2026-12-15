import Rule30.WatchHeadRelayBlock

/-!
One source step is exactly one complete block, including all
output and the first bit of the next input. On the empty tape
both dynamics stay put.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)
open CTS (Config)

def enter (p : Target) (i : Nat) (w : Word) : Frame := (size p*i,encode (size p) w)

def Linked (p : Target) (v : Config p.prog) (x : Frame) :=
  ∃ i,v.phase=phase p i ∧ x=enter p i v.tape

theorem begins (p : Target) (u : Word) : Linked p (CTS.initial p.prog u) (enter p 0 u) := by
  refine ⟨0,?_,rfl⟩
  apply Fin.ext;simp [phase,CTS.initial]

theorem quiet (p : Target) (j t : Nat) : run p (j,[]) t=(j,[]) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem zero (n : Nat) : encode n []=[] := rfl

theorem cons (n : Nat) (b : Bool) (w : Word) :
    encode n (b::w)=token n b++encode n w := by simp [encode]

theorem symbol (p : Target) (i : Nat) (b : Bool) (w : Word) :
    run p (enter p i (b::w)) (size p)=enter p (i+1) (w++p.emit (phase p i) b) := by
  let q := phase p i
  let v := Plan.pack p.width (p.prog.rules q)
  have g := record p (size p*i) (decide (q=p.mark)) b v (encode (size p) w)
    (chunk p i) (four p i)
  have l : 4*v.length=size p := by unfold v;rw [Plan.pack_length (p.fits q)];rfl
  have e : written (size p) b v=encode (size p) (p.emit q b) := by
    rw [written,Target.emit]
    cases b <;> simp [v,zero]
  rw [l,e,←join,←Nat.mul_succ] at g
  rw [enter,cons]
  exact g

theorem phaseNext (p : Target) (i : Nat) : p.inc (phase p i)=phase p (i+1) := by
  apply Fin.ext
  exact Nat.mod_add_mod ..

theorem block {p : Target} {v : Config p.prog} {x : Frame} (h : Linked p v x) :
    Linked p (CTS.next v) (run p x (size p)) := by
  obtain ⟨i,a,rfl⟩ := h
  cases v with
  | mk q w =>
    dsimp only at a ⊢
    subst q
    cases w with
    | nil =>
      refine ⟨i,rfl,?_⟩
      rw [enter,zero,quiet]
      rfl
    | cons b w =>
      rw [symbol]
      have e : CTS.next (p:=p.prog) ⟨phase p i,b::w⟩=
          ⟨p.inc (phase p i),w++p.emit (phase p i) b⟩ := by
        cases b <;> simp [CTS.next,Target.inc,Target.emit]
      rw [e,phaseNext]
      exact ⟨i+1,rfl,rfl⟩

theorem follows {p : Target} {v : Config p.prog} {x : Frame} (h : Linked p v x) (m : Nat) :
    Linked p (iterateSource CTS.next v m) (run p x (size p*m)) := by
  induction m generalizing v x with
  | zero => rw [Nat.mul_zero];exact h
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (size p*m) (size p),add,iterateSource]
    exact ih (block h)

theorem before (p : Target) (j i n : Nat) (b : Bool) (w : Word) (a : i<n) :
    let x := run p (j,token n b++w) i
    x.1=j+i ∧ x.2.head?=some b := by
  induction i generalizing j n w with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [run,iterateSource,token,List.replicate_succ]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e : run p (j,token (n+1) b++w) (i+1)=
          run p (j+1,token n b++(w++emit p j b)) i := by
        rw [token,List.replicate_succ,List.cons_append,run,iterateSource,next,
          List.append_assoc];rfl
      rw [e,show j+(i+1)=j+1+i by omega]
      exact ih _ _ _ (by omega)

end Rule30.HeadRelay
