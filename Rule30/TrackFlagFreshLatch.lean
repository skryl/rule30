import Rule30.TrackFlagFreshEngine

/-! Wait for ten consecutive payload ones. Their last bit locates
a packet boundary. Then ignore comparison results until the next
complete square starts. -/
namespace Rule30.TrackPairRead.Fresh
open Rotor.Front.Pair.Compass.Pulse (Word)
open TrackFlag.Slate
open Pocket (reduce short)
set_option Elab.async false
set_option maxHeartbeats 2200000

inductive Gate (A : Type) where
  | wait (i : Fin 10)
  | active (s : A)

variable {p : CTS.Program} {A : Type} {q e n : Nat} {w : Word}

def update (c : Engine p A) : Gate A → Bool → Gate A × Bool
  | .wait _,false => (.wait 0,false)
  | .wait i,true =>
    if h : i.val<9 then (.wait ⟨i.val+1,by omega⟩,false) else (.active c.start,false)
  | .active s,b => (.active (c.advance s b).1,(c.advance s b).2)

def awake (s : Gate A) := ∃u,s=.active u

def tracks (c : Engine p A) (x : Gate A) (y : Pipe p) :=
  match x with
  | .wait i => streak i.val y
  | .active s => follows (c.showState s) y

def locked (c : Engine p A) (x : Gate A) (y : Pipe p) :=
  ∃s,x=.active s ∧ c.showState s=reduce y

theorem more (p : CTS.Program) (g : matchAt q w e) (r : streak n (memory p q w e))
    (t : signal e=true) : streak (n+1) (feed (memory p q w e) true).1 := by
  let s := memory p q w e
  obtain ⟨z,b,_,_,h⟩ := contents p g
  have k : s.index.val≠0 := by
    have m : pull z s.index.val=true := h.symm.trans t
    intro f
    rw [pull,f,decide_eq_true_eq] at m
    omega
  have d : 2^n ∣ s.value.val+1 := r.resolve_left k
  have l : s.value.val<2^(s.index.val-4) := Pocket.compact ..
  have a : s.value.val<2048 := Nat.lt_of_lt_of_le l
    (Nat.pow_le_pow_right (by decide : (2:Nat)>0) (by omega : s.index.val-4≤11))
  change streak (n+1) (feed s true).1
  simp only [feed]
  split
  · right
    change 2^(n+1) ∣ (2*s.value.val+1)%65536+1
    rw [Nat.mod_eq_of_lt (by omega),Nat.pow_succ',show 2*s.value.val+1+1=2*(s.value.val+1) by omega]
    exact Nat.mul_dvd_mul_left _ d
  exact .inl rfl

theorem startTracks (c : Engine p A) (s : Pipe p) : tracks c (.wait 0) s :=
  .inr (Nat.one_dvd _)

theorem joined (c : Engine p A) (g : matchAt q w e) {x : Gate A}
    (h : tracks c x (memory p q w e)) :
    let b := signal e
    let z := update c x b
    let y := memory p q w (e+1)
    tracks c z.1 y ∧ (z.2=true → alarm p q w e=true) ∧
      (awake x → reset (memory p q w e) b → locked c z.1 y) := by
  let s := memory p q w e
  have u : memory p q w (e+1)=(feed s (signal e)).1 := by rw [memory,send,if_pos g]
  dsimp only
  rw [u,alarm,send,if_pos g]
  cases x with
  | wait i =>
    cases d : signal e with
    | false => exact ⟨startTracks _ _,by intro h;contradiction,by rintro ⟨_,h⟩;contradiction⟩
    | true =>
      simp only [update]
      split
      · exact ⟨more p g h d,by intro h;contradiction,by rintro ⟨_,h⟩;contradiction⟩
      rename_i k
      have b : i.val=9 := by omega
      change streak i.val s at h
      rw [b] at h
      have a : s.index.val=15 := tenth p g h d
      refine ⟨?_,by intro h;contradiction,by rintro ⟨_,h⟩;contradiction⟩
      show follows (c.showState c.start) (feed s true).1
      left
      rw [c.initial,feed,dif_neg (by omega)]
      rfl
  | active y =>
    have z : short (feed s (signal e)).1 := by rw [←u];exact Pocket.compact ..
    have a := c.consistent y _ (enough h z)
    simp only [update,tracks]
    rcases progress h (signal e) with ⟨j,k⟩|j
    · obtain ⟨t,b⟩ := Prod.mk.inj (a.trans j)
      exact ⟨.inl t,by intro m;rw [m] at b;contradiction,fun _ r => False.elim (k r)⟩
    obtain ⟨t,b⟩ := Prod.mk.inj (a.trans j)
    exact ⟨.inr t,fun m => b.symm.trans m,fun _ _ => ⟨_,rfl,t⟩⟩

theorem remains (c : Engine p A) (g : matchAt q w e) {x : Gate A}
    (h : locked c x (memory p q w e)) :
    locked c (update c x (signal e)).1 (memory p q w (e+1)) ∧
      (update c x (signal e)).2=alarm p q w e := by
  obtain ⟨s,rfl,t⟩ := h
  have u : memory p q w (e+1)=(feed (memory p q w e) (signal e)).1 := by
    rw [memory,send,if_pos g]
  have z : short (feed (memory p q w e) (signal e)).1 := by rw [←u];exact Pocket.compact ..
  have a := c.consistent s _ (enough (.inr t) z)
  rw [t] at a
  obtain ⟨j,k⟩ := Prod.mk.inj (a.trans (Pocket.fed _ _))
  rw [u,alarm,send,if_pos g]
  exact ⟨⟨_,rfl,j⟩,k⟩

end Rule30.TrackPairRead.Fresh
