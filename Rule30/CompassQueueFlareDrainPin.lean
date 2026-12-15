import Rule30.CompassQueueFlareDrainClock

/-!
The candidate tested at the fixed pin is a real nonempty residual
of the writes made by the draining source. The same statement holds
for indefinitely many zero candidates on a single infinite run.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
open Pulse (Word)
open Bell.Crest.Scan.Relay (Before)
open Bell.Crest.Scan.Panel (tickAt)
set_option Elab.async false

def pin (d : Nat) : Int := 10+13*↑(distance d)

def emission (w : Word) (j : Nat) :=
  let s := state w j
  if s.tape.head?=some true then program.rules s.phase else []

def writes (w : Word) : Nat → Word
  | 0 => []
  | j+1 => writes w j++emission w j

variable {d i j k : Nat} {w : Word}

theorem sameEmission (h : Before w (j+1)) :
    emission w j=Bell.Crest.Scan.Relay.output w j := by
  have e := h j (by omega)
  rw [emission,sameUntil (fun t l => h t (by omega)),Bell.Crest.Scan.Relay.output]
  generalize Relay.atStep w j=s at e ⊢
  dsimp only [copy]
  split
  · rename_i g
    rcases s with ⟨⟨a,l⟩,v⟩
    change a<3 at l
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl
    · rfl
    · exact False.elim (e ⟨rfl,g⟩)
    rfl
  rfl

theorem sameWrites (h : Before w j) : writes w j=Bell.Crest.Scan.Relay.written w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [writes,Bell.Crest.Scan.Relay.written,ih (fun t l => h t (by omega)),sameEmission h]

theorem residual (h : Before w j) (l : w.length≤j) :
    (state w j).tape=(writes w j).drop (j-w.length) := by
  rw [sameUntil h,sameWrites h,copy,Bell.Crest.Scan.Panel.accounting,List.drop_append_eq_append_drop,
    List.drop_eq_nil_of_le l,List.nil_append]

theorem physical (h : Before (data d i) (3*k+1)) :
    run (board d i) (tickAt k-1) (pin d)=false ∧
    (state (data d i) (3*k+1)).tape.head?.getD false=
      !run (board d i) (tickAt k) (pin d) := by
  have a := Bell.Crest.Scan.Panel.readAt h
  rw [encoded,translated,translated,east,east,pin,Int.add_sub_cancel,sameUntil h]
  have p := a.2.2.2.2.1
  rw [Bell.Crest.Scan.Panel.view,Bell.Crest.Scan.Panel.schedule] at p
  exact ⟨a.1,p⟩

theorem generated (h : i≤depth d) :
    let w := data d i
    let j := visit (depth d) i
    let t := tickAt (slot (depth d) i)
    w.length<j ∧ (writes w j).drop (j-w.length)=true::Relay.copies (depth d) ∧
    (state w j).tape=true::Relay.copies (depth d) ∧
    run (board d i) t (pin d)=false := by
  have a : Before (data d i) (visit (depth d) i) := fun j l => ((marked h).1 j l).2
  have l : (data d i).length<visit (depth d) i := by rw [data,length];unfold visit slot;omega
  have s : state (data d i) (visit (depth d) i)=cfg 1 (true::Relay.copies (depth d)) := packet h
  have b := (physical (k:=slot (depth d) i) a).2
  unfold visit at s
  rw [s] at b
  refine ⟨l,?_,congrArg CTS.Config.tape s,?_⟩
  · rw [←residual a (Nat.le_of_lt l)]
    exact congrArg CTS.Config.tape s
  exact Bool.not_eq_true _ ▸ (by simpa using b.symm : run (board d i)
    (tickAt (slot (depth d) i)) (pin d)≠true)

theorem beforeLive (d j : Nat) : Before (data d (depth d+1)) j :=
  fun t _ => ((Bell.Crest.Scan.Relay.noChoice (depth d)).1 t).2

theorem high (d k : Nat) :
    run (board d (depth d+1)) (tickAt k-1) (pin d)=false ∧
    run (board d (depth d+1)) (tickAt k) (pin d)=true := by
  let w := data d (depth d+1)
  have a := beforeLive d (3*k+1)
  refine ⟨(physical a).1,?_⟩
  have z := Bell.Crest.Scan.Panel.readAt a
  have m := beforeLive d (3*k+2) (3*k+1) (by omega)
  have p : ¬Cut.panel.fires (Bell.Crest.Scan.Panel.view w (3*k+1)) :=
    fun b => m (z.2.2.2.2.2.mp b)
  have q : Bell.Crest.Scan.Panel.view w (3*k+1) 10=true := by
    by_cases h : Bell.Crest.Scan.Panel.view w (3*k+1) 10=false
    · exact False.elim (p ((Cut.fires _).mpr ⟨z.2.1,z.2.2.1,z.2.2.2.1,h⟩))
    exact (Bool.not_eq_false _).mp h
  rw [Bell.Crest.Scan.Panel.view,Bell.Crest.Scan.Panel.schedule] at q
  rw [encoded,translated,east,pin,Int.add_sub_cancel]
  exact q

theorem recurring (d k : Nat) (l : 9*d+7≤3*k+1) :
    let w := data d (depth d+1)
    let j := 3*k+1
    (writes w j)[j-w.length]?=some false ∧
    run (board d (depth d+1)) (tickAt k-1) (pin d)=false ∧
    run (board d (depth d+1)) (tickAt k) (pin d)=true := by
  refine ⟨?_,high d k⟩
  have h := (physical (beforeLive d (3*k+1))).2
  rw [(high d k).2] at h
  have r := residual (beforeLive d (3*k+1)) (by rw [width];omega)
  have a : ¬CTS.halted (state (data d (depth d+1)) (3*k+1)) := quiet _ _
  rw [←List.head?_drop,←r]
  rw [CTS.halted] at a
  generalize (state (data d (depth d+1)) (3*k+1)).tape=v at h a ⊢
  cases v with
  | nil => contradiction
  | cons b v => exact congrArg some (show b=false from h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
