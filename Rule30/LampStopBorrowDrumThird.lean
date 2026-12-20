import Rule30.LampStopBorrowDrumTripleBlock

/-!
All-time exclusion and persistent detection on the third output line.
The first eight digits need no initial restriction. The remaining
history consists of the measured first subtraction packets, trailer,
and a supplied serial command stream.
-/
namespace Rule30.LampStop.Borrow.Drum
open Diagonal.Packets (readAt)
open Triple (trim key line Mode packet stop Valid)
open Script (Job value)

variable {x : Row} {j : Int} {g h r : Bool} {w : List Bool} {v : List Job} {T : Nat}

private theorem safe_third (a : Reads x (j-1) T (Mode.third.code w []))
    (p : Valid g h r) (e : trim (line x j T 9)=key g h r)
    (z : ∀n,readAt x (j+16-1) (T+10*w.length+18+n)=play v n) :
    Safe x (j+16) T (T+10*w.length+18) := by
  induction w generalizing g h r T with
  | nil =>
    have d : Reads x (j-1) T (stop++Mode.third.suffix) := by
      simpa only [Mode.code,Triple.program,Mode.more,Triple.route,List.append_nil] using a
    have u : Reads x (j+16-1) (T+10+8) (prefixWord v) := by
      intro i l
      rw [show T+10+8=T+10*(([] : List Bool).length)+18 by simp,z i,
        play,dif_pos (show i<epoch v from l)]
    apply block_safe (end_checked g h r) (passed_key d e) (clean v (guard v)) u
    rw [List.length_nil]
    change _≤T+10+8+epoch v
    rw [timing];unfold guard;omega
  | cons q w ih =>
    rw [Mode.code,Triple.program,List.append_assoc] at a
    obtain ⟨f,b⟩ := Triple.follow (j:=j) (n:=9) (packet q) _ a
    rw [Triple.packet_length] at f b
    rw [Triple.trimmed _ _ (by simp),e] at f
    obtain ⟨_,_,_,u,k⟩ := Triple.circuit g h r q p
    rw [List.length_cons,show T+10*(w.length+1)=T+10+10*w.length by omega] at z ⊢
    obtain ⟨l,d,c,n,_⟩ := ih b u (by rw [f,k]) z
    have t : Reads x (j-1) T (packet q) := by
      intro i l
      rw [a i (by rw [List.length_append];omega),List.getElem_append_left l]
    exact block_safe (packet_checked g h r q) (passed_key t e) c d n

theorem third_silent (a : Reads x (j-1) 0 (Mode.third.code w []))
    (p : Valid g h r) (e : trim (line x j 0 9)=key g h r)
    (z : ∀n,readAt x (j+16-1) (10*w.length+18+n)=play v n) :
    ∀t,t<10*w.length+18 → ¬tagged x (j+16) t := by
  have f := safe_third (v:=v) a p e (by simpa using z)
  rw [Nat.zero_add] at f
  exact f.silent

theorem third (a : Reads x (j-1) 0 (Mode.third.code w []))
    (p : Valid g h r) (e : trim (line x j 0 9)=key g h r)
    (z : ∀n,readAt x (j+16-1) (10*w.length+18+n)=play v n) (t : Nat) :
    alarm x (j+16) t ↔ 10*w.length+18+epoch v≤t ∧
      (t-(10*w.length+18))%3=0 ∧ value (Mode.third.value g h r w) v=true := by
  have k := (Triple.transfer a p e).live
  have u : Mode.third.time 0 w=10*w.length+18 := by
    rw [Mode.time,Nat.zero_add];rfl
  have q : Mode.third.distance=16 := by rfl
  rw [Mode.place,u,q,show j+16-↑(10*w.length+18:Nat)+1=j+16+1-↑(10*w.length+18:Nat)
    by omega,later,Nat.add_zero] at k
  exact guarded z k (third_silent a p e z) t

end Rule30.LampStop.Borrow.Drum
