import Rule30.LampStopBorrowToggleContactQuiet
import Rule30.LampStopBorrowToggleWriteFinite

/-!
Run an arbitrary sequence of the four unary Boolean operations and
non-destructive tests from one raw contact. A finite sequence needs
only checkerboard beyond its input, and its detector is silent forever
after its end. The same detector handles an infinite sequence.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact
open HiddenTile.Restart (Past)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def script (g : Write.Script) : Row := stock (Write.deck (Write.compile g)) 0
def program (v : List Write.Op) : Row :=
  Closed.strip (Write.deck (Write.Finite.source v)) 0 (12*v.length)

structure Landed (x y : Row) (b : Bool) (r : Nat) : Prop where
  silent : ∀t,t<r → ¬Probe.detector.fires (run x t)
  west : ∀i,i<7 → run x r i=launch y i
  data : run x r 7=b

variable {x y : Row} {b : Bool} {r : Nat} {v : List Write.Op} {g : Write.Script}

theorem Landed.ready (h : Landed x y b r) : Fits (run x (r+97)) (face (initial b) y) := by
  rw [run_add]
  exact enter h.west h.data

theorem Landed.waiting (h : Landed x y b r) (t : Nat) (l : t<r+97) :
    ¬Probe.detector.fires (run x t) := by
  by_cases p : t<r
  · exact h.silent _ p
  rw [show t=r+(t-r) by omega,run_add]
  exact quiet_entry h.west h.data _ (by omega)

theorem Landed.live (h : Landed x (script g) b r) (n : Nat) :
    run x (r+97+288*n) (-19)=Write.state g b n := by
  rw [run_add]
  exact Write.raw h.ready n

theorem Landed.infinite (h : Landed x (script g) b r) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃n,t=r+97+288*n+96 ∧ g n=.read ∧ Write.state g b n=true := by
  by_cases l : t<r+97
  · rw [iff_false_left (h.waiting t l)]
    rintro ⟨n,q,_⟩
    omega
  let u := t-(r+97)
  have q : t=r+97+u := by unfold u;omega
  rw [q,run_add,Write.exact_time (g:=g) (s:=b) h.ready]
  simp [Nat.add_assoc]

theorem Landed.raw (h : Landed x (program v) b r) (n : Nat) (l : n≤v.length) :
    run x (r+97+288*n) (-19)=Write.state (Write.Finite.script v) b n := by
  rw [run_add]
  exact Write.Finite.raw h.ready n l

theorem Landed.update (h : Landed x (program v) b r) (n : Nat) (l : n<v.length) :
    run x (r+97+288*(n+1)) (-19)=v[n].apply (run x (r+97+288*n) (-19)) := by
  rw [run_add,run_add x (r+97)]
  exact Write.Finite.apply h.ready n l

theorem Landed.finite (h : Landed x (program v) b r) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃n,∃l : n<v.length,t=r+97+288*n+96 ∧ v[n]=.read ∧ run x (r+97+288*n) (-19)=true := by
  by_cases l : t<r+97
  · rw [iff_false_left (h.waiting t l)]
    rintro ⟨n,_,q,_⟩
    omega
  let u := t-(r+97)
  have q : t=r+97+u := by unfold u;omega
  rw [q,run_add,Write.Finite.exact_time (v:=v) (s:=b) h.ready]
  constructor
  · rintro ⟨n,a,c,e,f⟩
    exact ⟨n,a,by omega,e,by rw [run_add];exact f⟩
  rintro ⟨n,a,c,e,f⟩
  exact ⟨n,a,by omega,e,by rwa [←run_add]⟩

private theorem left {p : Int} (a : Past y p) (l : p≤ -23) (w : Word) :
    Past (plant w y) (p-96) := by
  intro i u
  rw [plant,if_pos (by omega)]
  exact a.underneath (j:=1) (by omega) w.clock 24 i u

theorem west {p : Int} (a : Past y p) (l : p≤ -23) : Past (launch y) (p-388) := by
  have h : Past (face (initial false) y) p := fun i u => by
    rw [face,if_pos (by omega)];exact a i u
  have w := left (left (left h l (pulse false false 2)) (by omega) (pulse false false 1))
    (by omega) (idle false)
  have q : Past (lower y false) (p-336) := by
    intro i u
    rw [lower,block,if_pos (by omega)]
    exact w.underneath (j:=1) (by omega) (lane false).clock 12 i (by omega)
  intro i u
  rw [launch,target,block,if_pos (by omega)]
  exact q.underneath (j:=5) (by omega) (header false).clock 13 i (by omega)

theorem finite_west (v : List Write.Op) : Past (launch (program v)) (-411-1152*↑v.length) := by
  rw [show -411-1152*(v.length:Int)= -23-96*↑(12*v.length:Nat)-388 by omega]
  exact west (Closed.fixed _ _ _) (by omega)

end Rule30.LampStop.Borrow.Toggle.Contact
