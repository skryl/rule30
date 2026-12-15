import Rule30.CompassQueueFlareRejoinCode
import Rule30.CompassQueueFlareKeyPrepare

/-! The key is installed without using the output bit at contact.
At each preceding Queue command, both the physical key event
and the rolling raw mark fail. The board runs continuously. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
open Pulse (Word)
open CTS (initial next halted)
open Prefix (alarm)
open Quick.Seven.Library.Steer.Back (repair)
open Focus.Path (state elapsed)
open Fast (shape)

variable (w : Word) (m : Nat)

theorem readerEvent :
    alarm.eventually ((code m).row w) ↔
      (clock w m).RawReport [1,1,1,0] 3 3 0 := by
  rw [response]
  exact (clock w m).rawMarkedStep (p:=target) (loaded ..)
    ((clock w m).start (w:=w) rfl) 3

theorem frontEnd (h : 3≤w.length) :
    Focus.Path.live program w 3 ∧ (state program w 3).tape=out w ∧
    elapsed program w 3=count w := by
  have y : Focus.Path.live program w 3 := by
    intro i l
    have z := Focus.complete program (w.take i) (w.drop i)
    rw [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at z
    rw [state,z,halted,Focus.cfg]
    intro e
    have q := congrArg List.length e
    rw [List.length_append,List.length_drop,List.length_nil] at q
    omega
  have e : (state program w 3).tape=out w := by
    have z := Focus.complete program (w.take 3) (w.drop 3)
    rw [List.take_append_drop,List.length_take,Nat.min_eq_left h] at z
    rw [state,z,out,if_neg (by omega)]
    rfl
  refine ⟨y,e,?_⟩
  rw [elapsed,e,show 3*3=9 from rfl,←age]
  omega

theorem guarded (i : Nat) (l : i<3) (h : 3≤w.length) :
    let n := elapsed program w i
    let q := clock w m
    let x := run ((code m).row w) (2*n)
    2*n<ticks w ∧ ¬Key.event x ∧ ¬alarm.fires x ∧
    ¬q.Mark 4 3 (q.row n) ∧
    q.parse (q.row n) (3*i) (state program w i).tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove [1,1,1,0] (q.row n) d ↔ d=t) ∧
      n+t=elapsed program w (i+1) ∧ q.State (next (state program w i)) (n+t) := by
  obtain ⟨g,_,z⟩ := frontEnd w h
  have b := Focus.Path.earlier (loaded w m) (w:=w) rfl g l
  rw [z] at b
  have a : 2*elapsed program w i<ticks w := by unfold ticks;omega
  obtain ⟨d,e⟩ := Key.clear (began w m) (opening w m) (Nat.le_of_lt a)
  have r := Focus.Path.move (loaded w m) (w:=w) rfl
    (i:=i) (fun j p => g j (by omega))
  dsimp only
  rw [fromWord,Prefix.fires]
  refine ⟨a,fun s => (Nat.ne_of_lt a) (e.mp s),d,?_,r.2.1,r.2.2⟩
  rintro ⟨j,v,p,q⟩
  have k := (Focus.Path.reaches (p:=program) (w:=w) (k:=i)
    (fun j t => g j (by omega))).2
  rw [(((clock w m).parsed k ..).mp q).1] at p
  omega

theorem preloaded :
    board w m=repair (incoming w m) (ticks w) (pin w m-1)
      (Key.stencil (station w m) true) := by
  have a : 0<ticks w := by
    by_cases h : 3≤w.length
    · have q := (guarded w m 0 (by decide) h).1
      omega
    have g := (Queue.range 0 w).2
    have f : launch 0 w≤2^6 := Nat.le_trans g
      (Nat.pow_le_pow_right (by decide) (by unfold Queue.limit;omega))
    rw [ticks,count,if_pos (by omega)]
    omega
  rw [board,pin]
  generalize ticks w=n at *
  cases n
  · omega
  exact Key.prepare ..

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
