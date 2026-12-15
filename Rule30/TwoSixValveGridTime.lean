import Rule30.TwoSixValveGridSignal

/-!
The instruction number has an address-only clock window. The lowest
changed time bit is fixed ahead of execution, even though the higher
bits use the feedback from the physical writes.
-/
namespace Rule30.Two.Six.Valve.Grid
open Ray (Table)
open Ray.Field (Board)
open Log (Holds address budget)

variable {s : Board} {o k : Nat} {w v : List Nat}

private theorem unique {i j : Nat} (h : s.after i=s.after j) : i=j := by
  have t := congrArg Board.width h
  simp only [Board.after] at t
  omega

private theorem multiple (h : Holds s o w) (a : Log.legal v)
    (b : Log.send s o v=s.after k) : 2^address o w.length ∣ k := by
  induction v generalizing w s k with
  | nil =>
    have u := unique ((Log.after_zero s).trans b)
    rw [←u]
    exact Nat.dvd_zero _
  | cons d v ih =>
    obtain ⟨l,g⟩ := Log.legal_cons.mp a
    obtain ⟨j,_,_,u⟩ := ((h.write l).sent g).time
    have x := ih (h.write l) g u
    rw [Log.send_cons,u,Log.write,Log.after_add] at b
    rw [←unique b,Log.delay,h.limit]
    have e : address o w.length≤address o (w++[d]).length := by
      simp only [address,List.length_append,List.length_singleton];omega
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_trans (Nat.pow_dvd_pow 2 e) x)

theorem minimum (h : Holds s o w) (a : Log.legal v)
    (b : Log.send s o v=s.after k) : 2^address o (w++v).length≤7*k+2^address o w.length := by
  induction v generalizing w s k with
  | nil =>
    rw [List.append_nil]
    omega
  | cons d v ih =>
    obtain ⟨l,g⟩ := Log.legal_cons.mp a
    obtain ⟨j,_,_,u⟩ := ((h.write l).sent g).time
    have x := ih (h.write l) g u
    rw [Log.send_cons,u,Log.write,Log.after_add] at b
    rw [←unique b]
    have j' : 2^address o w.length ∣ Log.delay s o d := by
      rw [Log.delay,h.limit]
      exact Nat.dvd_mul_right _ _
    have l' := Nat.le_of_dvd (h.cost l).1 j'
    rw [List.append_assoc,List.singleton_append,
      show address o (w++[d]).length=address o w.length+3 by
        simp only [address,List.length_append,List.length_singleton];omega,
      Nat.pow_add,show 2^3=8 from rfl] at x
    omega

theorem floor_time (h : Holds s o w) (a : Log.legal v) (l : 2≤v.length)
    (b : Log.send s o v=s.after k) : 9*2^(address o (w++v).length-6)≤k := by
  have u := minimum h a b
  have j : address o w.length+6≤address o (w++v).length := by
    simp only [address,List.length_append];omega
  have t := Nat.pow_le_pow_right (by decide : 0<2)
    (show address o w.length≤address o (w++v).length-6 by omega)
  have e : 2^address o (w++v).length=2^(address o (w++v).length-6)*64 := by
    rw [←show 2^6=64 from rfl,←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  omega

private theorem pivot (h : Holds s o w) (a : Log.legal (6::v))
    (b : Log.send s o (6::v)=s.after k) :
    ¬2^(address o w.length+1) ∣ k := by
  rintro ⟨j,rfl⟩
  have t := Log.keep h.good (Nat.lt_succ_self (address o w.length)) j
  have g := (h.sent a).result.word w.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero,b,
    Log.cell,t,first_one h] at g
  exact (show ∀ a b : Bool, Log.triple true a b≠6 by decide) _ _ g

variable {m : Nat} (p : Table m) (c : Ray.State m)

def frontier (n : Nat) := address (Ray.ROM.length m)
  (count m (initialCount c) (initialWidth c) n)

theorem jump (n : Nat) : frontier c n+15≤frontier c (n+1) := by
  simp only [frontier,count,address,initialWidth]
  omega

theorem cost (n : Nat) :
    2^(frontier c n) ∣ elapsed p c n ∧ ¬2^(frontier c n+1) ∣ elapsed p c n ∧
    9*2^(frontier c (n+1)-6)≤elapsed p c n ∧
    elapsed p c n+9*2^(frontier c n)≤9*2^(frontier c (n+1)) := by
  let u := state p c n
  let z := iterateSource (Finite.step p) (Finite.initial c) n
  let o := Ray.ROM.length m
  have h := ready p c n
  let v := block p u.layout.command.1++(Finite.step p z).2
  obtain ⟨w,_,g⟩ := h.fit.active.ready.data.old
  have a : Log.legal v := Log.legal_both.mpr
    ⟨legal p u.layout.command.1,Log.digits_legal (h.fit.active.ready.data.ok.step p).2⟩
  have x : Log.send u.board o v=u.board.after (elapsed p c n) := by
    have y := (timing p c n).2
    rw [show state p c (n+1)=step u false from Log.next_step ..,board h,(path h.fit).normal] at y
    exact y
  have f : frontier c n=address o (w++Log.raw z).length := by
    rw [frontier,←(layout p c n).1,h.fit.count,g.limit]
  have b : frontier c (n+1)=address o (w++Log.raw z++v).length := by
    have e := (ready p c (n+1)).fit.count
    rw [show state p c (n+1)=step u false from Log.next_step ..,board h,(path h.fit).normal] at e
    rw [frontier,←(layout p c (n+1)).1,show state p c (n+1)=step u false from Log.next_step ..,
      e,(g.sent a).result.limit]
  obtain ⟨i,_,l,y⟩ := (g.sent a).time
  have t := unique (y.symm.trans x)
  rw [t] at l
  rw [f,b]
  exact ⟨multiple g a x,pivot g a x,floor_time g a
    (by simp only [v,List.length_append,size];omega) x,l⟩

end Rule30.Two.Six.Valve.Grid
