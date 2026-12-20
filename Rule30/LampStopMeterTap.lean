import Rule30.LampStopMeterCompareSlot

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000

/-!
A raw carry tap in three different dormant switches. The tap is the
complement of the incoming bit at age six. Changing it in a diagnostic
run causes the opposite bit to emerge on time, with exactly the ordinary
western output. No alternate continuation has been supplied.
-/

namespace Field.Machine.Finite.Beacon.Tap
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def changed (x : Tape) (n : Nat) := RingScan.replace (steps x 6) (n+2) (!(steps x 6 (n+2)))

private def past (c : Bool) := ((register c).take 6).reverse
private def later (c : Bool) := (register c).drop 6
private def raw (c : Bool) (w : Nat) := Repeat.manyBits (past c) w
private def head := ((stack 1).reverse.take 6).reverse
private def rest (k : Nat) := (stack k).reverse.drop 6

variable {x : Tape} {n w l k t : Nat} {c a : Bool}

private theorem enter (hn : 2≤n) (h : Mark x n (register c)) :
    trace (steps x 6) n 6=past c ∧ Future (changed x n) n (later c) := by
  have u : Future x n ((past c).reverse++later c) := by
    rw [past,later,List.reverse_reverse,List.take_append_drop]
    exact h.future
  obtain ⟨p,q⟩ := Live.split u
  have s : (past c).length=6 := by cases c <;> rfl
  rw [At,s] at p
  rw [s] at q
  refine ⟨p,Race.Guard.agree hn q ?_⟩
  intro j hj
  rw [changed,RingScan.replace,if_neg (by omega)]

private theorem switched (h : trace (steps x 6) n 6=past c)
    (g : Window x n (l+2) w.testBit) :
    Window (changed x n) n (l+2) (raw c w ^^^ 4).testBit := by
  intro i hi
  have u : steps x 6 (n+i)=(raw c w).testBit i := by
    change drop (steps x 6) n i=_
    rw [Repeat.before,h,raw,←Repeat.many_ok]
    exact fillLocalMany (x:=drop x n) (y:=w.testBit) g _ i hi
  rw [changed,RingScan.replace,u,Nat.testBit_xor,
    show (4:Nat).testBit i=decide (i=2) by
      rw [show 4=2^2 by rfl,Nat.testBit_two_pow]
      by_cases e : i=2 <;> simp [e,Ne.symm]]
  by_cases e : i=2
  · subst i
    simp [u]
  · simp [e]

private theorem bridge (hn : 2≤n) (h : Mark x n (register c))
    (g : Window x n (l+2) w.testBit)
    (size : 0<l) (showing : (raw c w).testBit 2=(!c))
    (f : free l (Range.pack w l) head.reverse=true)
    (e : examine l (raw c w ^^^ 4) [] (later c) (rest k++register (!c))=true)
    (date : (rest k).length=t) (join : (rest k).reverse++head=stack k) :
    steps x 6 (n+2)=(!c) ∧ Mark (steps (changed x n) t) (n+(l+2)) (register (!c)) ∧
    drop (steps (changed x n) t) (n+(l+2))=fillTrace (stack k) (drop x (n+(l+2))) := by
  obtain ⟨u,v⟩ := enter hn h
  have z : trace (steps x 6) (n+(l+2)) 6=head := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 j] at g ⊢
    exact free_ok (Range.inside g) f
  have s := switched u g
  have b : 4≤(later c).length := by cases c <;> decide
  rw [past_irrelevant b _ _ _ (trace (changed x n) n 4)] at e
  have d := examine_ok hn s rfl v e
  have i : Future (changed x n) (n+(l+2))
      ((rest k).reverse.reverse++register (!c)) := by
    rw [List.reverse_reverse]
    exact d
  obtain ⟨r,m⟩ := Live.split i
  rw [At,List.length_reverse,date] at r
  rw [List.length_reverse,date] at m
  refine ⟨?_,⟨m⟩,?_⟩
  · change drop (steps x 6) n 2=_
    rw [Repeat.before,u,←showing,raw,←Repeat.many_ok]
    exact fillLocalMany (x:=drop x n) (y:=w.testBit) g _ 2 (by omega)
  · have a : drop (changed x n) (n+(l+2))=drop (steps x 6) (n+(l+2)) := by
      funext j
      rw [drop,changed,RingScan.replace,if_neg (by omega)]
      rfl
    rw [Repeat.before,r,a,Repeat.before,z,←fill_append,join]

theorem exchange (hn : 2≤n) (h : Mark x n (register c))
    (g : Window x n 76 (Compare.mix a a).testBit) :
    steps x 6 (n+2)=(!c) ∧ Mark (steps (changed x n) 42) (n+76) (register (!c)) ∧
    drop (steps (changed x n) 42) (n+76)=fillTrace (stack 4) (drop x (n+76)) := by
  apply bridge (l:=74) (k:=4) (t:=42) hn h g (by decide) _ _ _ rfl rfl <;>
    cases a <;> cases c <;> decide +kernel

theorem plain (hn : 2≤n) (h : Mark x n (register c))
    (g : Window x n 56 (Station.key false).testBit) :
    steps x 6 (n+2)=(!c) ∧ Mark (steps (changed x n) 30) (n+56) (register (!c)) ∧
    drop (steps (changed x n) 30) (n+56)=fillTrace (stack 3) (drop x (n+56)) := by
  apply bridge (l:=54) (k:=3) (t:=30) hn h g (by decide) _ _ _ rfl rfl <;>
    cases c <;> decide +kernel

end Field.Machine.Finite.Beacon.Tap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
