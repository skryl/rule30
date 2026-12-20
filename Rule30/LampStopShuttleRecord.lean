import Rule30.LampStopShuttleWindow

/-!
Replace a complete generated record using only its value, with the
same two local codewords at all positions and all lengths. The result
is exactly the corresponding row of a fresh unedited run. This is a
causal comparison, not a change made during the ordinary experiment.
-/
namespace Rule30.LampStop.Shuttle.Record
open Packet TritLatch TrackSpool
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2600000

structure Family (f : Loader) (l m : Nat) : Prop where
  len : ∀ bs : Word,bs.length=l → (f bs).2.length=m
  same : ∃ s u,∀ bs : Word,bs.length=l → f bs=(s,commands bs++u)

instance (m j : Nat) (i : Int) : Decidable (band m j i) := by
  unfold band
  infer_instance

def insert (m j t : Nat) (b : Bool) (x : Row) : Row :=
  fun i => if band m j i then atTime t b (i-focus m j) else x i

def set (m t j : Nat) : Word → Row → Row
  | [],x => x
  | b::w,x => set m t (j+1) w (insert m j t b x)

variable {f : Loader} {l m j t : Nat} {a c bs : Word} {b : Bool} {i : Int}

theorem board (l : Nat) : Family loader l (Shuttle.width l) := by
  refine ⟨fun bs h => ?_,stateBit true,[],fun bs _ => ?_⟩
  · simp [loader,full,h]
  simp [loader]

theorem Family.coded (g : Family f l m) (h : bs.length=l) (p : bs[j]?=some b) (u : t≤60)
    (w : band m j i) :
    run ((encoding f).row bs) t i=atTime t b (i-focus m j) := by
  obtain ⟨s,r,v⟩ := g.same
  have e : (f bs).2=commands bs++r := by rw [v _ h]
  rw [←g.len _ h] at w ⊢
  exact fixed e p u w

theorem Family.exterior (g : Family f l m) (a c : Word) (b d : Bool)
    (h : (a++b::c).length=l) (v : i<focus m a.length-2934 ∨ focus m a.length-326≤i) :
    (encoding f).row (a++b::c) i=(encoding f).row (a++d::c) i := by
  have q : (a++d::c).length=l := by simpa using h
  by_cases u : i≤ -216*(m:Int)
  · exact independent _ _ _ _ ((g.len _ h).trans (g.len _ q).symm) i
      (by rwa [g.len _ h])
  obtain ⟨s,r,w⟩ := g.same
  rw [carries _ _ _ (by rw [g.len _ h];omega),carries _ _ _ (by rw [g.len _ q];omega)]
  simp only [TritLatch.raw,g.len _ h,g.len _ q]
  simp only [w _ h,w _ q,Machine.initial]
  split
  · let k := Loom.packet m i
    have z : k<(lead a).length ∨ (lead a).length+8≤k := by
      rw [lead,List.length_append,extent,length,size]
      unfold k Loom.packet
      unfold focus cut at v
      omega
    have p := Shuttle.skip _ (rest c++r) k z b d
    unfold k Loom.packet at p
    rw [show -(i-origin m)-1=origin m-i-1 by omega]
    change (trit.command (future _ (_ / 326))).testBit _ =
      (trit.command (future _ (_ / 326))).testBit _
    rw [factor,factor,List.append_assoc (_++_),List.append_assoc (_++_),p]
  rfl

theorem Family.outside (g : Family f l m) (a c : Word) (b d : Bool)
    (h : (a++b::c).length=l) (t : Nat)
    (v : i+↑t<focus m a.length-2934 ∨ focus m a.length-326≤i-↑t) :
    run ((encoding f).row (a++b::c)) t i=run ((encoding f).row (a++d::c)) t i := by
  induction t generalizing i with
  | zero => exact g.exterior a c b d h (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (i:=i-1) (by omega),ih (i:=i) (by omega),ih (i:=i+1) (by omega)]

theorem Family.swap (g : Family f l m) (a c : Word) (b d : Bool)
    (h : (a++b::c).length=l) (u : t≤60) :
    insert m a.length t d (run ((encoding f).row (a++b::c)) t)=
      run ((encoding f).row (a++d::c)) t := by
  funext i
  rw [insert]
  split
  · rename_i v
    exact (g.coded (bs:=a++d::c) (by simpa using h) (by simp) u v).symm
  rename_i v
  exact g.outside _ _ _ _ h _ (by unfold band at v;omega)

theorem Family.extend (g : Family f l m) (a c d : Word)
    (h : (a++c).length=l) (q : c.length=d.length) (u : t≤60) :
    set m t a.length d (run ((encoding f).row (a++c)) t)=
      run ((encoding f).row (a++d)) t := by
  induction c generalizing a d with
  | nil =>
    have e : d=[] := List.length_eq_zero_iff.mp q.symm
    rw [e,set]
  | cons b c ih =>
    cases d with
    | nil => simp at q
    | cons r d =>
      rw [set,g.swap a c b r h u]
      have e := ih (a++[r]) d (by simp at h ⊢;omega) (by simpa using q)
      simpa only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,
        List.cons_append,List.nil_append] using e

theorem Family.replace (g : Family f l m) (bs cs : Word)
    (h : bs.length=l) (q : cs.length=l) (u : t≤60) :
    set m t 0 cs (run ((encoding f).row bs) t)=run ((encoding f).row cs) t :=
  g.extend [] bs cs h (h.trans q.symm) u

theorem replace (bs cs : Word) (q : bs.length=cs.length) (u : t≤60) :
    set (Shuttle.width bs.length) t 0 cs (run (code.row bs) t)=run (code.row cs) t :=
  (board _).replace bs cs rfl q.symm u

end Rule30.LampStop.Shuttle.Record
