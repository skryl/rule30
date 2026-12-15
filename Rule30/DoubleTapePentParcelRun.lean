import Rule30.DoubleTapePentParcelList

/-!
Exact times, literal coordinates and stage answers for any sequence
of finite words, including endpoints and incomplete final blocks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
open Two.Feedback
open Flash (alarm)
set_option Elab.async false

def duration (v : Words) : Nat → Nat
  | 0 => 0
  | n+1 => duration v n+8610*((v n).length/12)+8391
def date (v : Words) (n : Nat) := duration v n+8610*((v n).length/12)+1443
def result (v : Words) (s : State) (n : Nat) :=
  label (Five.eval (letters v (n+1)) (label s))
def input (v : Words) := Stream.input (plan v)
def finite (v : Words) (n : Nat) := Flash.input (plan v) (count v n)

variable {i j n k : Nat} {v : Words}

theorem partial_clock (v : Words) (n : Nat) (l : k≤(v n).length/12) :
    Stream.clock (plan v) (count v n+k)=Stream.clock (plan v) (count v n)+8610*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,Stream.clock,ih (by omega)]
    have e : (payload v (count v n+k)).length=12 := by
      have a := small v (count v n+k)
      by_cases g : (payload v (count v n+k)).length<12
      · obtain ⟨j,u,w⟩ := (size v (n:=n+1) (i:=count v n+k)
          (by rw [count_next];omega)).2.mp g
        by_cases z : j=n
        · subst j;rw [count_next] at w;omega
        have := mono v (show j+1≤n by omega)
        omega
      omega
    have r : (plan v (count v n+k)).period=8610 := by rw [plan,period (small _ _),if_pos e]
    rw [r];omega

theorem completion (v : Words) (n : Nat) :
    (plan v (count v n+(v n).length/12)).device.cost=35 :=
  (event _ _).mpr ⟨n,(count_next _ _).symm⟩

theorem clock (v : Words) (n : Nat) : Stream.clock (plan v) (count v n)=duration v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_next,Stream.clock,partial_clock v n (Nat.le_refl _),ih,
      Loop.period,completion,duration]

theorem at_mark (v : Words) (e : i+1=count v (n+1)) :
    Tempo.stamp (plan v) i=date v n := by
  rw [count_next] at e
  rw [Nat.succ.inj e,Tempo.stamp,partial_clock v n (Nat.le_refl _),clock,
    completion,date,Flash.elapsed]

theorem state (v : Words) (s : State) (n : Nat) :
    Stream.state (plan v) s (count v n)=label (Five.eval (letters v n) (label s)) := by
  have h (j : Nat) (l : j≤count v n) :
      Stream.state (plan v) s j=label (Five.eval ((tape v n).take j).flatten (label s)) := by
    induction j with
    | zero => exact (unlabel _).symm
    | succ j ih =>
      rw [Stream.state,ih (by omega),plan,next (small _ _),unlabel,stable v l,
        List.take_succ_eq_append_getElem l,List.flatten_append,List.flatten_cons,
        List.flatten_nil,List.append_nil,Five.compose]
  simpa only [count,List.take_length,letters] using h (count v n) (Nat.le_refl _)

theorem events (v : Words) (s q : State) (t : Nat) :
    (alarm 35 q).fires (run (input v s) t) ↔ ∃ j,t=date v j ∧ result v s j=q := by
  rw [input,Tempo.live (mixed _) (show 35≤40 by decide)]
  constructor
  · rintro ⟨i,c,rfl,g⟩
    obtain ⟨j,e⟩ := (event _ _).mp c
    rw [e,state] at g
    exact ⟨j,at_mark v e,g⟩
  rintro ⟨j,rfl,g⟩
  have e := (count_next v j).symm
  exact ⟨_,completion v j,(at_mark v e).symm,by rw [e,state];exact g⟩

theorem finite_events (v : Words) (n : Nat) (s q : State) (t : Nat) :
    (alarm 35 q).fires (run (finite v n s) t) ↔
      ∃ j,j<n ∧ t=date v j ∧ result v s j=q := by
  rw [finite,Tempo.report (mixed _) (show 35≤40 by decide)]
  constructor
  · rintro ⟨i,l,c,rfl,g⟩
    obtain ⟨j,u,e⟩ := (marked v l).mp c
    rw [e,state] at g
    exact ⟨j,u,at_mark v e,g⟩
  rintro ⟨j,u,rfl,g⟩
  have e := (count_next v j).symm
  have z : count v (j+1)≤count v n := mono v u
  exact ⟨_,by omega,completion v j,(at_mark v e).symm,by rw [e,state];exact g⟩

theorem command (v : Words) (s : State) (l : i<(payload v j).length) :
    run (input v s) (Stream.clock (plan v) j+tick i) (site i)=(payload v j)[i] := by
  have a := (Stream.execute (plan v) s j).1
  rw [input,run_add]
  exact pin a.prepared a.2 l

theorem finite_command (v : Words) (s : State) (h : j<count v n)
    (l : i<(payload v j).length) :
    run (finite v n s) (Stream.clock (plan v) j+tick i) (site i)=(payload v j)[i] := by
  have a := Flash.prepared (plan v) (count v n) s (Nat.le_of_lt h)
  rw [finite,run_add]
  exact pin (a.current h) a.2 l

theorem bound (v : Words) (n : Nat) :
    duration v n≤8610*((letters v n).length/12)+8391*n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [duration,letters_next,List.length_append]
    omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
