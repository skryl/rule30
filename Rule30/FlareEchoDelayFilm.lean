import Rule30.FlareEchoDelay

/-! Temporal and spatial translation of loss trials. In all cases
the recorded column remains fixed at site 2, from tick zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo.Delay
open DoubleRelay.Bobbin.Track
open Quick.Seven.Library.Steer.Back (repair restore)
open Pin.Passage (Verdict)
set_option Elab.async false
variable {x y : Row} {r a i j h : Int} {t u n m k v d : Nat} {w b : Bool}

theorem Repeats.mul (p : Repeats x r d) (k : Nat) : Repeats x r (d*k) := by
  induction k with
  | zero => intro j _;simp [run]
  | succ k ih =>
    intro j l
    rw [Nat.mul_succ,Nat.add_comm (d*k) d,run_add,
      show j+↑(d+d*k)=j+↑(d*k)+↑d by omega,
      Echo.translate (x:=run x d) (y:=x) (c:=↑d) (d:=r) p _ (by omega),ih j l]

theorem Repeats.switch (p : Repeats x r d) (u : Nat) (i : Int) (drop : Bool) :
    Echo.switch (install x r d) (d+u) (i+spread d) drop =
      Beam.east (Echo.switch x u i drop) (spread d) := by
  funext j
  cases drop
  · exact p.future _ _
  rw [Echo.switch,Beam.east,Echo.switch,if_pos rfl,if_pos rfl,
    Quiet.Beam.veto,Quiet.Beam.veto,p.future]
  simp only [show j=i+spread d ↔ j-spread d=i by omega]

theorem Repeats.cut (p : Repeats x r d) (u v : Nat) (i : Int) (w b : Bool) :
    Echo.cut (install x r d) (d+u) v (i+spread d) w b =
      Beam.east (Echo.cut x u v i w b) (spread d) := by
  funext j
  rw [Echo.cut,Beam.east,Echo.cut]
  by_cases l : j<i+spread d+↑v
  · rw [if_pos l,if_pos (by omega),p.switch,Beam.translate]
  rw [if_neg l,if_neg (by omega),Nat.add_assoc,
    show i+spread d+↑v=i+↑v+spread d by omega,p.switch]
  rfl

theorem Repeats.edited (p : Repeats x r d) (t u v : Nat) (i : Int) (w b : Bool) (j : Int) :
    run (Echo.cut (install x r d) (d+u) v (i+spread d) w b) (d+t-(d+u+v)) j =
      run (Echo.cut x u v i w b) (t-(u+v)) (j-spread d) := by
  rw [p.cut,Beam.translate,show d+t-(d+u+v)=t-(u+v) by omega]

theorem filmAt (l : u+v≤t) (f : Pin.Fits t a)
    (plain : Pin.Port (run x t) a)
    (port : Pin.Port (run (Echo.cut x u v i w b) (t-(u+v))) a) :
    Verdict (Echo.film x u v i w b)
      (run (Echo.cut x u v i w b) (t-(u+v)) a) (t+2*a.toNat-3) := by
  let y := repair x (u+v) (i+↑v) (Echo.cut x u v i w b)
  have splice : run y (u+v)=Echo.cut x u v i w b :=
    (restore (x:=x) (t:=u+v) (r:=i+↑v) (y:=Echo.cut x u v i w b)
      (fun _ h => Echo.east _ _ _ _ _ _ h)).1
  have g : run y t=run (Echo.cut x u v i w b) (t-(u+v)) := by
    rw [←splice,←run_add,Nat.add_sub_of_le l]
  rw [←g] at port
  have eq : Echo.film x u v i w b=fun n => run y n 2 := by
    funext n
    rw [Echo.film]
    split
    · rw [f.exterior plain (by omega : n≤t) _ (by decide),
        f.exterior port (by omega : n≤t) _ (by decide)]
    rw [←splice,←run_add,Nat.add_sub_of_le (by omega)]
  rw [eq,←g]
  exact Pin.Passage.record port f

theorem Repeats.verdict (p : Repeats x r d) (l : u+v≤t) (f : Pin.Fits t a)
    (plain : Pin.Port (run x t) a)
    (port : Pin.Port (run (Echo.cut x u v i w b) (t-(u+v))) a) :
    Verdict (Echo.film (install x r d) (d+u) v (i+spread d) w b)
      (run (Echo.cut x u v i w b) (t-(u+v)) a) (d+t+2*(a+spread d).toNat-3) := by
  have q := filmAt (by omega : d+u+v≤d+t) (fits f d) (p.port plain)
    (shiftPort port (p.edited t u v i w b))
  rw [p.edited,Int.add_sub_cancel] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Echo.Delay
