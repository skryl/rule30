import Rule30.PentaEqualRetry

/-! The first wake may be dropped without touching the echo.
The repeating ray also visits every phase of a period-143 clock.
It is a data carrier, and can already be high before the command. -/
namespace Rule30.Penta.Equal.Retry
open Rotor.Front.Pair.Compass
open Queue.Flare
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 400000
variable {x y w b : Bool}
open DoubleRelay.Bobbin.Track
open Pin.Passage (Verdict pair)

def release (x y w b : Bool) := Echo.cut (row x y) (issue x y) 2048 (whereAt x y) w b

theorem before (x y w b : Bool) (n : Nat) (l : n<issue x y+2048) :
    trial x y w b n=run (row x y) n 2 := by
  rw [trial,Echo.film,if_pos l]

theorem support (x y w b : Bool) (j : Int)
    (l : j<whereAt x y-2048 ∨ whereAt x y+2048<j) :
    release x y w b j=run (row x y) (issue x y+2048) j := by
  rcases l with p|p
  · exact Echo.farWest _ _ _ _ _ _ (by omega)
  exact Echo.east _ _ _ _ _ _ (by omega)

theorem readEcho (h : (x || y)=true) (w b : Bool) :
    release x y w b (whereAt x y+2048)=b := by
  have r : run (row x y) (issue x y+2048) (whereAt x y+2048)=true := repeats h 1
  exact Echo.ray w b r

/-- Replace the western wake only. The entire natural ray and everything
farther east remains untouched, with no reinsertion at the echo tick. -/
theorem afterLoss (x y : Bool) (j : Int) :
    release x y false true j=
      if j<whereAt x y+2048 then
        run (Quiet.Beam.veto (row x y) (issue x y) (whereAt x y)) 2048 j
      else run (row x y) (issue x y+2048) j := rfl

theorem repair (h : (x || y)=true) :
    (∀j≥whereAt x y+2048, release x y false true j=run (row x y) (issue x y+2048) j) ∧
    (∀j,j≠whereAt x y+2048 → release x y false true j=release x y false false j) ∧
    release x y false true (whereAt x y+2048)=true ∧
    release x y false false (whereAt x y+2048)=false ∧
    ((∃n,pair (trial x y false true) n) ↔ ¬∃n,pair (trial x y false false) n) := by
  refine ⟨fun j l => ?_,fun j l => ?_,readEcho h false true,readEcho h false false,?_⟩
  · rw [afterLoss,if_neg (by omega)]
  · by_cases z : j<whereAt x y+2048
    · rw [release,release,Echo.wake _ _ _ _ _ (by omega),Echo.wake _ _ _ _ _ (by omega)]
    rw [support _ _ _ _ _ (by omega),support _ _ _ _ _ (by omega)]
  rw [delivered h (by decide),bothLost h]
  exact ⟨fun p q => q p,Classical.byContradiction⟩

/-- There is a high at every temporal phase and every spatial residue,
in each block of 143 echoes. The two residues are linked by the ray. -/
theorem visits (h : (x || y)=true) (start : Nat) (r : Fin 143) :
    ∃n, start≤n ∧ n<start+143 ∧ (issue x y+2048*n)%143=r.val ∧
      run (row x y) (issue x y+2048*n) (whereAt x y+↑(2048*n:Nat))=true := by
  let d := (r.val+143-(issue x y+2048*start)%143)%143
  let m := (28*d)%143
  exact ⟨start+m,by omega,by unfold m;omega,
    by unfold m d;omega,repeats h _⟩

theorem earlier (h : (x || y)=true) :
    run (row x y) (issue x y-2048) (whereAt x y-2048)=true := by
  have l : 2048≤issue x y := by cases x <;> cases y <;> decide +kernel
  have p : whereAt x y=5309148+↑(issue x y) := by
    rw [whereAt,sourceSite,geometry.2.2.1];omega
  have a := translates x y (issue x y-2048) (whereAt x y-2048) (by omega)
  rw [Nat.sub_add_cancel l,Int.sub_add_cancel] at a
  rw [←a]
  exact repeats h 0

end Rule30.Penta.Equal.Retry
