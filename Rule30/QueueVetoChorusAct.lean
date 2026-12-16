import Rule30.QueueVetoXnorResult
import Rule30.PentaChorusUniversal

/-! One-tick adapter for a falling Flare high. The west through 280
is fixed. The live bit at 281, with unrestricted eastern neighbors,
lands complemented at 280 in the actual Vane sampling aperture. -/
namespace Rule30.QueueVeto.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackChime
open DoubleRelay.Bobbin.Track (Quiet.Beam)
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Ready)
open Quick.Seven.Library.Steer.Back (forward predecessor repair restore)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1700000

def chamber := Vane.chamber Vane.control
def support : Row := fun i => decide (i=279)
def target : Row := fun i =>
  if i<276 then Octet.target chamber (i-276)
  else if i≤279 then decide (i=277 ∨ i=278)
  else step support i

def template := predecessor support target 279
def Fits (x : Row) := ∀ i<281,x i=template i
def changed (x : Row) : Row := fun i => if i=281 then !(x i) else x i

variable {x : Row} {v : Bool} {t : Nat}

theorem earlier : step template=target := by
  apply forward
  intro i h
  rw [target,if_neg (by omega),if_neg (by omega)]

theorem plate (f : Fits x) (i : Int) (h : i≤279) : step x i=target i := by
  rw [←earlier,step,step,f _ (by omega),f _ (by omega),f _ (by omega)]

theorem invert (f : Fits x) : step x 280=(!(x 281)) := by
  have a : x 279=true := by rw [f _ (by decide),template,predecessor,if_pos (by decide)];rfl
  have b : x 280=false := by rw [f _ (by decide),template,predecessor,if_pos (by decide)];rfl
  change localRule (x 279) (x 280) (x 281)=_
  rw [a,b]
  cases x 281 <;> rfl

theorem landing (f : Fits x) : Xnor.Returned (step x) (!(x 281)) := by
  let p := view (step x) 276
  have h : Routing.Op.LeftEq p (Octet.target chamber) := by
    intro i l
    unfold p
    rw [view,plate f _ (by omega),target,if_pos (by omega),show 276+i-276=i by omega]
  have c : Packet.Has p 0 2 2 := by
    intro i l
    unfold p
    rw [view,plate f _ (by omega),target,if_neg (by omega),if_pos (by omega)]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  have r : Octet.read p=(!(x 281)) := by
    change Eye.logic (step x 278) (step x 279) (step x 280)=_
    rw [plate f _ (by decide),plate f _ (by decide),invert f]
    have a : target 278=true := by rw [target,if_neg (by decide),if_pos (by decide)];decide
    have b : target 279=false := by rw [target,if_neg (by decide),if_pos (by decide)];decide
    rw [a,b]
    cases x 281 <;> decide
  have z := Octet.contact h c
  rw [r] at z
  unfold p at z
  have w (u : Row) : view (view u 276) (-276)=u := by
    funext j
    rw [view,view,←Int.add_assoc,show (276:Int)+(-276)=0 by decide,Int.zero_add]
  rw [HiddenTile.Fir.view_run,w] at z
  exact z

def lag := 2100092

theorem storage (f : Fits x) (dense : Bool) (t : Nat) :
    test count dense x (t+lag) ↔ x 281=false ∧ ∃k,t=2097152*k := by
  have h := Xnor.trace (landing f) dense (t+(lag-1))
  rw [show t+lag=1+(t+(lag-1)) by unfold lag;omega,Beacon.Long.shift]
  change test count dense (step x) _ ↔ _
  rw [h,Bool.not_eq_true']
  apply and_congr_right
  intro _
  exact exists_congr fun k => by unfold lag;omega

theorem veto (f : Fits x) (dense : Bool) :
    test count dense (changed x) lag ↔ x 281=true := by
  have s : Fits (changed x) := by
    intro j l
    rw [changed,if_neg (by omega),f _ l]
  have u := storage s dense 0
  rw [Nat.zero_add,changed,if_pos rfl] at u
  rw [u]
  simp
  intro _
  exact ⟨0,rfl⟩

theorem repeated (f : Fits (run x t)) : HiddenTile.Birch.Returns x (t+1+1034844) 2097152 := by
  have r := landing f
  have a := Xnor.loop r 0
  have b := Xnor.loop r 2
  have eq : Vane.phase (2+1)=Vane.phase (0+1) := by decide
  unfold Xnor.Latched at a b
  rw [eq] at b
  intro i l
  rw [Nat.add_assoc,run_add x (t+1),run_add x (t+1),run]
  rcases (show i<0 ∨ i=0 by omega) with d|rfl
  · exact (b.base _ d).trans (a.base _ d).symm
  have p : ∀v,0<HiddenTile.Holly.Home.Sixteen.span
      (Octet.encode 2 (Vane.phase (0+1)) (Vane.remembered v)) := by decide +kernel
  exact (b.word 0 (p _)).symm.trans (a.word 0 (p _))

theorem exterior (f : Fits (run x t)) :
    ∃ a p,0<p ∧ a+p≤2^(2*(t+1+1034844+2097152)) ∧ HiddenTile.Birch.Exterior x a p :=
  (repeated f).exterior (by decide)

end Rule30.QueueVeto.Chorus
