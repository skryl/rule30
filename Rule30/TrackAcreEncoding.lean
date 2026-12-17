import Rule30.TrackAcreWiring

/-! An ordinary finite patch for the signed copies. West and east
periods, patch origin, offsets and detector are independent of w. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Watched.Control.Seven.Edge.Sound
open RelayGate
set_option Elab.async false

def boundary : Period :=
  ⟨List.ofFn fun i : Fin 533 => Canal.ground 275 i.val, by rw [List.length_ofFn];omega⟩

theorem boundary_read (i : Nat) : boundary.read i=Canal.ground 275 i := by
  simp only [boundary,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,Canal.period]

theorem west_side (w : Word) : Canal.Lower (copy w) 0 275 := by
  rw [wired,active]
  have h := release (basis w) false
  exact Quiet.lower (fun i l => Shell.untouched h i (by unfold Fold.endAt;omega)) (Shell.start h)

def span (m : Nat) := Fold.window (count m)+275

private theorem past (x : Row) (z : Int) (a : ∀j>z,x j=false) (t : Nat)
    (j : Int) (h : z+t<j) : run x t j=false := by
  induction t generalizing j with
  | zero => exact a _ (by omega)
  | succ t ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem east_side (w : Word) (j : Int) (h : ↑(span w.length)<j) : copy w j=false := by
  rw [wired,active,install,Penta.Parity.layout]
  apply past _ (Fold.window (count w.length)) _ _ _ (by unfold span at h;omega)
  intro k g
  have p := (Fold.mount (word (basis w) false) true true).right k
  simp only [Fold.mount,size,basis,List.length_map] at p
  exact p g

def code : Encoding where
  left := boundary
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn fun i : Fin (span w.length) => copy w (1+↑i.val)

theorem layout (w : Word) : code.row w=copy w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases h : i≤0
  · rw [if_pos (by omega),boundary_read]
    have e := west_side w (1-i-1).toNat
    rw [show (0:Int)-↑(1-i-1).toNat=i by omega] at e
    exact e.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (1:Int)+↑(i-1).toNat=i by omega]
  next g =>
    simp only [List.length_ofFn] at g
    rw [east_side _ i (by omega)]
    exact (show ∀j,(⟨[false],by decide⟩ : Period).read j=false by intro j;simp [Period.read]) _

theorem length (w : Word) : (code.data w).length=span w.length := by
  simp only [code,List.length_ofFn]
theorem input (u v : Word) (a : Bool) :
    code.row (u++a::v) (lead (u.length+1+v.length) u.length)=a := by
  rw [layout,wired,positive]

theorem field (w : Word) (t : Nat) :
    run (code.row w) t=run (install (basis w) false) (275+t) := by
  rw [layout,wired,active,run_add]

theorem answer (w : Word) :
    Fold.Result (code.row w) 275 (Fold.error (count w.length))
      (!TrackRibbon.odd (TrackRibbon.burst (basis w))) := by
  rw [layout,wired,active]
  have h := release (basis w) false
  simp only [basis,List.length_map] at h
  exact Fold.response h (by unfold Fold.endAt;omega)

theorem correct (w : Word) (e : TrackRibbon.permitted w) :
    alarmBit.eventually (code.row w) ↔ Halts CTS.next CTS.halted
      (TrackRibbon.source (TrackRibbon.input (basis w) false)) := by
  have g : (basis w).map TrackRibbon.useful=w := by
    simp [basis,List.map_map,Function.comp_def,datum,TrackRibbon.useful]
  have h := TrackRibbon.criterion (basis w) false (TrackRibbon.admits (by rwa [g]))
  rw [h]
  cases f : TrackRibbon.odd (TrackRibbon.burst (basis w)) with
  | false => exact iff_of_true ⟨_,((answer w).1 (by rw [f];rfl)).2.1⟩ rfl
  | true => exact iff_of_false ((answer w).2 (by rw [f];rfl)).2.1 (by decide)

end Rule30.TrackAcre
