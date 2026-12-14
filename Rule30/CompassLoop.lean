import Rule30.CompassTransfer

/-!
After the transfer, one controller can repeat its gate list forever.
The periodic exteriors in this version may depend on the list and
the threshold. The same exteriors work for every tested count.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Ruler
open Reflect (Cmd wire)
open MotionDriver (build)

def loop (d : Bool) (q c : Nat) (u : List Cmd) :=
  source d q c (load (wire u))

def time (q : Nat) (u : List Cmd) (n : Nat) :=
  start q+40+n*Reflect.duration u

theorem ongoing (d : Bool) (q c : Nat) (u : List Cmd) (lo : 9*q+3≤c) (n : Nat) :
    Reflect.Live (run (loop d q c u) (time q u n))
      (pivot q) (Reflect.cycle u (answer d q c) n) (wire u) := by
  rw [time,loop,run_add]
  exact (source.out lo).loop n

theorem operation (d a : Bool) (q c r : Nat) (u v : List Cmd)
    (lo : 9*q+3≤c) (n : Nat) :
    let w := u++(readGate a r)::v
    let z := loop d q c w
    let t := time q w n+Reflect.duration u
    run z t (pivot q-3)=a ∧
    run z (t+(177+70*r)) (pivot q+1)=(!(run z t (pivot q-3) && run z t (pivot q+1))) := by
  let w := u++(readGate a r)::v
  have e := ongoing d q c w lo n
  rw [← Reflect.fixed w] at e
  have m := Reflect.at_boundary u ((readGate a r)::v) e
  have h := Reflect.trigger (a:=a) m.left
  dsimp only
  rw [run_add _ _ (177+70*r),run_add _ _ (Reflect.duration u)]
  refine ⟨h,?_⟩
  rw [h,m.read,show 177+70*r=(readGate a r).ticks by
    change 177+70*r=7+10*(15+6*r)+20+10*r
    omega]
  exact m.next.read.trans (Reflect.Gate.nand_ok a _)

theorem periodic (d : Bool) (q : Nat) (u : List Cmd) :
    ∃ (a : Int) (p : Nat), 0<p ∧ ∀ c, (∀ j<a, loop d q c u (j-p)=loop d q c u j) ∧
      ∀ j, gap c+31≤j → loop d q c u j=false := by
  obtain ⟨k,b,hb,_,rep⟩ := (build u).periodic
  let c := 9*q+3
  let y := loop d q c u
  let t := start q+40
  have live := source.out (y:=wire u) (d:=d) (q:=q) (c:=c) (Nat.le_refl _)
  have left (j : Int) (lo : j+t≤pivot q) :
      frame y t j=wire u (pivot q-j-t).toNat := by
    have h := live.left (pivot q-j-t).toNat
    rw [show pivot q-↑(pivot q-j-t).toNat=j+t by omega] at h
    exact h
  have e : Pulse.eventuallyRepeats y := by
    apply Pulse.half_period t t b (pivot q-t-k-b) hb
    intro j lo
    rw [left _ (by omega),left _ (by omega),
      show (pivot q-j-t).toNat=(pivot q-(j+b)-t).toNat+b by omega]
    exact rep _ (by omega)
  obtain ⟨a,p,hp,eq⟩ := e
  refine ⟨min a 0,p,hp,fun l => ⟨?_,fun j hi => source.tail _ _ _ _ _ hi⟩⟩
  intro j lo
  unfold loop
  rw [source.fixed _ _ l c _ _ (by omega)]
  exact (eq j (by omega)).trans (source.fixed _ _ c l _ _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.Port
