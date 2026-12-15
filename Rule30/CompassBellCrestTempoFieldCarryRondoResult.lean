import Rule30.CompassBellCrestTempoFieldCarryRondoPins

/-! The same stationary readout on arbitrary streams, finite inputs to the growing Clave source, and their actual Siren flag assignments. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Carol (Band Leads Initial code time distance date)
open Rotor.Front.Pair.Compass
open Flare.Carry (Clave.compiled)
open Watched.Control.Seven.Edge.Sound (Break face beat alarmBit Failed)

variable {s : Nat → Bool} {x : Row} {w : Word} {j t : Nat}

theorem standalone (a : Band x j true) :
    Carol.Written (run x) j ∧
    First x 0 (stamp j) ∧
    (∀i<stamp j+93,¬Popped (run x i) 0) ∧
    Drains (run x (stamp j+93)) 0 ∧
    Break x (stamp j+106) := by
  have h := (wired a).drains
  exact ⟨Carol.fixed.written (fun _ _ _ _ => rfl) a,(detected a).1,
    h.2.1,h.1,(detected a).2⟩

theorem sameTime (a : First x 0 j) (b : First x 0 t) : j=t := by
  rcases Nat.lt_trichotomy j t with l|l|l
  · exact False.elim (b.2 j l a.1)
  · exact l
  exact False.elim (a.2 t l b.1)

theorem precise (s : Nat → Bool) (t : Nat) :
    First (Carol.row s) 0 t ↔ ∃j,t=stamp j ∧ Leads s j := by
  constructor
  · intro h
    rcases Carol.classify s with ⟨j,q,_⟩|⟨u,_⟩
    · exact ⟨j,sameTime h (detected q.band).1,q⟩
    rw [Carol.allLow u] at h
    exact False.elim (absent t h.1)
  rintro ⟨j,rfl,p⟩
  exact (detected p.band).1

theorem stream (s : Nat → Bool) :
    let y := Carol.row s
    ((∃t,pins 0 (run y t)=key) ↔ ∃j,s j=true) ∧
    ((∃t,Popped (run y t) 0) ↔ ∃j,s j=true) ∧
    ((∃t,Signature (run y t) 0) ↔ ∃j,s j=true) ∧
    (Failed y ↔ ∃j,s j=true) := by
  refine ⟨?_,?_,?_,(Carol.stream _).2⟩
  · rcases Carol.classify s with ⟨j,p,_⟩|⟨u,_⟩
    · exact iff_of_true ⟨_,(detected p.band).1.1⟩ ⟨j,p.2⟩
    rw [Carol.allLow u]
    exact iff_of_false (fun ⟨t,h⟩ => absent t h) (by simp [u])
  · rcases Carol.classify s with ⟨j,p,_⟩|⟨u,_⟩
    · exact iff_of_true ⟨_,(wired p.band).drains.1.popped⟩ ⟨j,p.2⟩
    rw [Carol.allLow u]
    exact iff_of_false (fun ⟨t,h⟩ => dormant (b:=0) (standby t) h.signature) (by simp [u])
  rcases Carol.classify s with ⟨j,p,_⟩|⟨u,_⟩
  · exact iff_of_true ⟨_,(wired p.band).drains.1.popped.signature⟩ ⟨j,p.2⟩
  rw [Carol.allLow u]
  exact iff_of_false (fun ⟨t,h⟩ => dormant (b:=0) (standby t) h) (by simp [u])

theorem marked (w : Word) (t : Nat) :
    First (Carol.code.row w) 0 t ↔ ∃j,t=stamp j ∧ Initial w j := by
  rw [Carol.installedCode,Carol.launch,precise]
  simp only [Carol.first,Initial]

theorem generated (w : Word) :
    let x := Carol.code.row w
    let flag := ∃k,Siren.alarm (Siren.after (Clave.compiled w) k).tape=true
    ((∃t,pins 0 (run x t)=key) ↔ flag) ∧
    ((∃t,Popped (run x t) 0) ↔ flag) ∧
    ((∃t,Signature (run x t) 0) ↔ flag) ∧
    (Failed x ↔ flag) := by
  dsimp only
  rw [←(Carol.exact w).1,Carol.installedCode,Carol.launch,(Carol.stream _).1]
  exact stream _

theorem trigger (h : Initial w j) (v : Input) :
    let x := Carol.code.row w
    let y := movie x (inlet j) v
    (∀t<stamp j,y t=run x t) ∧ pins 0 (y (stamp j))=v ∧
    ((∃t,Popped (y t) 0) ↔ v=key) ∧
    ((∃t,alarmBit.fires (y t)) ↔ v=key) ∧
    ((∃t,y (t+13) 0≠y t 0) ↔ v=key) := by
  obtain ⟨a,b,r⟩ := (wired h.active).controls v
  exact ⟨a,b,((wired h.active).trigger v).2.1,r⟩

theorem missed (h : Initial w j) (k : Nat) (l : k<j) :
    let x := Carol.code.row w
    let y := Carol.change x k 0 57
    Carol.Written y j ∧ ∀t,face (y t)=beat t :=
  Carol.suppressed l (h.prior k l) h.active

end Rule30.ForwardLoom.Rondo
