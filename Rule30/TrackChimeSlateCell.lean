import Rule30.TrackChimeSlateWriter

/-! A writer ray retains a single counter and one of three delay
states. No lookup of time, address or reference voltage occurs in
the transition. The only binary Rule 30 input is the four-site test. -/
namespace Rule30.TrackChime.Slate
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Cell (p : CTS.Program) := Fin (Snap.capacity p) × Option Bool
abbrev Message (p : CTS.Program) := Option (Fin (Snap.modulus p)) × Bool

theorem finite (p : CTS.Program) : Fabric.Small (Cell p × Message p) := inferInstance

def advance {p : CTS.Program} (s : Cell p) (v : Message p) (hit : Bool) :
    Cell p × Message p × Bool :=
  let r := s.1
  let clock : Fin (Snap.capacity p) :=
    ⟨(r.val+v.2.toNat)%Snap.capacity p,Nat.mod_lt _ (Snap.nonzero p)⟩
  match v.1 with
  | none => ((clock,s.2),(none,v.2),false)
  | some a =>
    let chosen := Snap.hit (p:=p) (r,false) a v.2
    let arm := if hit then some chosen else none
    let next := if hit then none else some (if s.2.isSome then Snap.inc p a else a)
    let pulse := (v.2 && !hit) || s.2.getD false
    ((clock,arm),(next,pulse),v.2 && hit && (Snap.decode p a).isNone)

variable (p : CTS.Program) (w : Word) (j n : Nat)

def pending := Divider.rack (beat p w j) (select p w j (wire p w j)) n 0

theorem valid (h : pending p w j n=true) : boost p w j n=true := by
  obtain ⟨m,l,e,u⟩ := (Divider.load _ _ _ _).mp h
  have v : select p w j (wire p w j) m=true := ((Bool.and_eq_true _ _).mp e).2
  have b : loss p w j m=true := ((Bool.and_eq_true _ _).mp v).1
  refine (Divider.load _ _ _ _).mpr ⟨m,l,?_,u⟩
  rw [Divider.delay,((Bool.and_eq_true _ _).mp e).1,Bool.true_and]
  exact b

def cell : Cell p :=
  (Divider.slot (wire p w j) (Snap.capacity p) (Snap.nonzero p) n,
    if boost p w j n then some (pending p w j n) else none)

def message : Message p :=
  (if on p w n j then some (tone p w n j) else none,wire p w j n)

theorem cleared : cell p w j 0=(⟨0,Snap.nonzero p⟩,none) := by
  apply Prod.ext
  · apply Fin.ext
    simp [cell,Divider.slot,Divider.tally]
  rfl

theorem state :
    advance (cell p w j n) (message p w j n) (sample (Cone.row p w) n j)=
      (cell p w j (n+1),message p w (j+1) n,fire p w j n) := by
  have h : (⟨((cell p w j n).1.val+(wire p w j n).toNat)%Snap.capacity p,
      Nat.mod_lt _ (Snap.nonzero p)⟩ : Fin (Snap.capacity p))=(cell p w j (n+1)).1 :=
    Fin.ext (Divider.localSlot _ _ (Snap.nonzero p) _).symm
  have b : boost p w j (n+1)=(if on p w n j then out p w n j else boost p w j n) := by
    unfold boost;rw [Divider.rack];rfl
  have r : pending p w j (n+1)=(if on p w n j then select p w j (wire p w j) n
      else pending p w j n) := by
    unfold pending;rw [Divider.rack];rfl
  have y : Snap.hit (p:=p) ((cell p w j n).1,false) (tone p w n j) (wire p w j n)=
      Snap.mask (Snap.app p (Snap.mode p (tone p w n j)) (Snap.decode p (tone p w n j)))
        (wire p w j) n :=
    Snap.gated p w j (wire p w j) n _
  have f : (cell p w j n).2.getD false=pending p w j n := by
    by_cases z : boost p w j n=true
    · simp [cell,z]
    have m : pending p w j n=false := Bool.eq_false_iff.mpr (fun a => z (valid _ _ _ _ a))
    simp [cell,z,m]
  have a : (cell p w j n).2.isSome=boost p w j n := by
    cases z : boost p w j n <;> simp [cell,z]
  have u : wire p w (j+1) n=((wire p w j n && !out p w n j) ||
      (on p w n j && pending p w j n)) := rfl
  have m : cell p w j (n+1)=((cell p w j (n+1)).1,
      if boost p w j (n+1) then some (pending p w j (n+1)) else none) := rfl
  rw [m,b,r]
  cases v : on p w n j
  · simp only [message,v,advance,h,fire,alarm,u,out,v,on,
      Bool.false_and,Bool.not_false,Bool.and_true,Bool.or_false,Bool.and_false,
      Bool.false_eq_true,if_false]
    rfl
  cases z : sample (Cone.row p w) n j <;>
    simp only [message,v,advance,h,fire,alarm,u,f,a,y,tone,select,on,out,v,z,
      Bool.true_and,Bool.false_and,Bool.not_false,Bool.not_true,Bool.and_true,Bool.or_false,
      Bool.and_false,Bool.false_or,Bool.false_eq_true,if_true,if_false]

end Rule30.TrackChime.Slate
