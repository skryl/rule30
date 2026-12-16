import Rule30.CompassQueueFlareDriftSwitchWest

/-! With m fixed, one distant input bit chooses a delayed alteration to a freshly produced pair. The two physical pins for writing and reading are fixed independently of the delay. The last theorem records the dependence of the source interpretation on the chosen grid width. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Bell.Crest.Scan.Relay (Contact)
open Center (word_bit)
open Center.Reverse (word short)

variable {m n j d t : Nat}

theorem literal (m n : Nat) :
    row m n=Copy.flip bare (26+286*↑(launchIndex m n)) := by
  have v := (Mill.Socket.independent bare (launchIndex m n) false false false).1
  rw [(Mill.Socket.ready _).opened.unchanged] at v
  rw [show 26+286*↑(launchIndex m n)=Mill.Socket.lhs (launchIndex m n) false by
    unfold Mill.Socket.lhs Mill.Socket.off Mill.base;simp;omega]
  exact v

theorem ordinary_step (h : j<launchIndex m n) (u : j+1≠2*n) :
    Next (sent m n j) (sent m n (j+1)) := by
  by_cases e : j<2*n
  · rw [before e,before (by omega : j+1<2*n)]
    exact steady_step m j
  have a : j-2*n<last m := by unfold launchIndex at h;omega
  rw [show j=2*n+(j-2*n) by omega,following (by omega),
    Nat.add_assoc,following (by omega)]
  refine ⟨(exactly (Nat.le_refl m)).1.2 _ (by unfold span;unfold last at a;omega),?_⟩
  exact (Duet.advance ..).symm

theorem head (m n : Nat) :
    let j := 2*n+2*m
    let q := 5*m+6
    let x := row m n
    sent m n j=Scan.low ([true,true]++pairs m) ∧
    readAt m bare j=Scan.low ([false,true]++pairs m) ∧
    run x (testAt j) (line q)=false ∧ run bare (testAt j) (line q)=true ∧
    Quiet (ring x j q) ∧
    First (double (ring bare j q)) (tickAt m (launchIndex m n)) := by
  have c : station m (2*m)=5*m+6 := by unfold station last;omega
  have h := landed (Nat.le_refl (2*m)) n
  have a := remove (Nat.le_refl (2*m)) n
  have b := insert (Nat.le_refl (2*m)) n
  dsimp only [start] at h a b
  rw [c] at h a b
  dsimp only
  refine ⟨?_,?_,h.1,h.2,a.1,b.1⟩
  · rw [←show start n (2*m)=2*n+2*m by rfl,altered (Nat.le_refl _),frame_eq,remaining,
      Nat.sub_self]
    rfl
  rw [negative,steady,if_pos (by omega)]
  rfl

theorem two_edits (p : 0<d) (h : d≤2*m) (n : Nat) :
    let j := 2*n
    let q := last m
    let u := check m j q d
    Quiet (quieted j q d) ∧
    watch bare j q (testAt (j+d)) (line (q-d))=false ∧
    (∀t<j,u t=steady m t) ∧
    (∀r<d,u (j+r)=frame m r true) ∧
    (∀t,j+d≤t → u t=steady m t) := by
  dsimp only
  have v : d≤last m := by unfold last;omega
  refine ⟨restored_trace p v _,observed p v _,?_,?_,fun _ l => restored_tape p v l m⟩
  · intro s l
    rw [check,restore,if_pos (by unfold tickAt testAt;split <;> omega)]
    exact (prior _ _ _ _ _ l).trans (negative m s)
  intro r l
  rw [check,restore,if_pos (by unfold tickAt testAt;split <;> omega)]
  have b := (insert (by omega : 0≤2*m) n).2.2 (2*n+r) (by unfold start;omega)
    (by unfold launchIndex;omega)
  dsimp only [station,Nat.sub_zero,start,Nat.add_zero] at b
  exact b.trans (altered (by omega : r≤2*m) n)

theorem two_readings (m n : Nat) :
    let y := m+2*n
    let x := row m (7*n)
    let w := data y y
    let k := launchIndex m (7*n)
    x=code.row w ∧
    (∀ j,j≤k → readAt y x j=source w j) ∧
    (∀ j,j<2*(7*n) → readAt m x j=steady m j) ∧
    First (double (trace x 2)) (tickAt m k) ∧ tickAt m k=tickAt y k := by
  dsimp only
  have p : launchIndex m (7*n)=span (m+2*n) (m+2*n) := by unfold launchIndex last span;omega
  have v : row m (7*n)=code.row (data (m+2*n) (m+2*n)) := by
    rw [row,p,loaded (Nat.le_refl _)]
  refine ⟨v,?_,fun _ h => before h _,(coincidence m (7*n)).2.1,?_⟩
  · intro j h
    rw [v,read_marked (Nat.le_refl _) (by omega : j≤span (m+2*n) (m+2*n))]
  rw [dated,p,exhaust]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch
