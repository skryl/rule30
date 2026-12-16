import Rule30.DoubleRelayBobbinTrackLatchDuoEastLock

/-! Both columns through the listening deadline repeat exactly,
including on the edited orbit. A single early witness therefore
persists after any number of missed copies. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (P v : Word)

theorem spacing (i d n : Nat) :
    launch P v i d n=launch P v i d 0+band P v i d*(7*n) := by
  rw [spend,spend,index,index,retry,retry,Nat.mul_zero,Nat.add_zero,
    Nat.mul_add (stepSize P v i),Nat.mul_add 28,←Nat.add_assoc,band,
    show 28=4*7 from rfl]
  ac_rfl

theorem shielding (i d : Nat) :
    site P v i 0-↑(width P v i d) ≤
      post P v i d 0-1-↑(launch P v i d 0-tick P v i+span P v i d:Nat) := by
  have b := radius P v i
  have m : tick P v i≤launch P v i d 0 := by rw [spend];omega
  simp only [site,date,delay,Nat.mul_zero,Nat.add_zero]
  rw [tap,post,anchor,width,lag,span]
  omega

variable {P v} {i t : Nat}

theorem echo (l : t≤tick P v i) (d n : Nat) {j : Nat} (r : j≤span P v i d)
    {s : Int} (m : -1≤s) :
    run (insert P v i t) (launch P v i d n-t+j) (post P v i d n+s)=
      run (insert P v i t) (launch P v i d 0-t+j) (post P v i d 0+s) := by
  have e : Rightmost (run (insert P v i t) (tick P v i-t))
      (run (row P v) (tick P v i)) (site P v i 0) := by
    have q : date P v i 0=tick P v i := by simp [date,delay]
    simpa only [q] using altered_ray P v i 0 (show t≤date P v i 0 by omega)
  have z : Holds (run (insert P v i t) (tick P v i-t))
      (site P v i 0-↑(width P v i d)) (band P v i d) :=
    ((holds P v i).altered e).extend _
  have k := shielding P v i d
  have b := z.copy (7*n) (launch P v i d 0-tick P v i+j) (post P v i d 0+s)
    (by omega)
  have v' := spacing P v i d n
  have u : tick P v i≤launch P v i d 0 := by rw [spend];omega
  have c : post P v i d n+s=post P v i d 0+s+↑(band P v i d*(7*n):Nat) := by
    unfold post anchor;omega
  rw [←run_add,←run_add,
    show tick P v i-t+(launch P v i d 0-tick P v i+j+band P v i d*(7*n))=
      launch P v i d n-t+j by omega,
    show tick P v i-t+(launch P v i d 0-tick P v i+j)=launch P v i d 0-t+j by omega,
    ←c] at b
  exact b

theorem witness (b : samples P v true i=false) (l : t≤tick P v i) (d : Nat) :
    ∃j : Nat, ∃s : Int, j≤span P v i d ∧ (s= -1 ∨ s=0) ∧
      ∀n,run (insert P v i t) (launch P v i d n-t+j) (post P v i d n+s)=true := by
  have x := linked_ray P v b d 0 (t:=t) (by rw [spend];omega)
  obtain ⟨j,r,u⟩ := x
  rcases u with a|a
  · refine ⟨j,-1,r,Or.inl rfl,?_⟩
    intro n;rw [echo l d n r (by omega),←Int.sub_eq_add_neg]
    exact a
  refine ⟨j,0,r,Or.inr rfl,?_⟩
  intro n;rw [echo l d n r (by omega),Int.add_zero]
  exact a

theorem one {H : Prop} (h : Emitter P v H) (b : samples P v true i=false)
    (l : t≤tick P v i) (d : Nat) :
    ∃j : Nat, ∃s : Int, j≤span P v i d ∧ (s= -1 ∨ s=0) ∧ ∀n,
      run (row P v) (launch P v i d n+j) (post P v i d n+s)=false ∧
      run (insert P v i t) (launch P v i d n-t+j) (post P v i d n+s)=true := by
  obtain ⟨j,s,r,m,y⟩ := witness b l d
  exact ⟨j,s,r,m, fun n => ⟨low h b d n j r _ (by omega) (by omega),y n⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
