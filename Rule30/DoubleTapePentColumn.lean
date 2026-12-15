import Rule30.DoubleTapePentBeatRun

/-! A command of the same duration always shields the same portion of the
stationary column. No bound on the number of passes is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)

variable {x y z : Row} {v : Loop} {t : Nat} {q : State}

theorem shield {qs : List Nat} (s : qs.all Dense.safe=true)
    (a : LeftEq x (Dense.load qs z)) (b : LeftEq y (Dense.load qs z))
    (j : Int) (hi : j+6*qs.length≤ -13) (l : t<13*qs.length) :
    run x t j=run y t j := by
  induction qs generalizing x y j t with
  | nil => simp at l
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at s
    rw [List.length_cons] at hi l
    by_cases f : t<13
    · exact light_cone (fun i _ r => (a.trans b.symm) i (by omega))
    have m := Dense.shielded s.1
    have e (u : Row) : (Dense.cmd c).turn u=shift (run u 13) (-6) := by
      funext i
      change run u 13 (i+13-19)=run u 13 (i+ -6)
      congr 1;omega
    have ax := (readied m (y:=Dense.load cs z) a).2
    have by' := (readied m (y:=Dense.load cs z) b).2
    rw [e] at ax by'
    have g := ih s.2 ax by' (j+6) (by omega) (t:=t-13) (by omega)
    change run (fun i => run x 13 (i-6)) (t-13) _=
      run (fun i => run y 13 (i-6)) (t-13) _ at g
    rw [Recurrent.translate,Recurrent.translate,←run_add,←run_add,
      Nat.add_sub_of_le (by omega),show j+6-6=j by omega] at g
    exact g

def keys (v : Loop) := exitCodes++(v.device.tape++commands)
theorem safe (v : Loop) : (keys v).all Dense.safe=true := by
  rw [keys,List.all_append,List.all_append,exit_safe,v.device.safe,Pent.safe];rfl
theorem count (h : v.device.cost=10) : (keys v).length=86 := by
  rw [keys,List.length_append,List.length_append,show exitCodes.length=41 by rfl,
    show commands.length=35 by rfl,show v.device.tape.length=10 from h]
theorem down (a : Down x (v.make z)) :
    LeftEq (shift x (-2)) (Dense.load (keys v) (fill v.drift z)) := by
  rw [keys,Five.Device.tape_append,Five.Device.tape_append]
  exact a

theorem early (h : v.device.cost=10) (a : Down x (v.make z))
    (b : Down y (v.make z)) (l : t<1118) : trace x t=trace y t := by
  have u := shield (safe v) (down a) (down b) (-533) (by rw [count h];decide)
    (t:=t) (by rw [count h];omega)
  change run (fun i => x (i-2)) t (-533)=run (fun i => y (i-2)) t (-533) at u
  rw [Recurrent.translate,Recurrent.translate] at u
  exact u

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
