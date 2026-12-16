import Rule30.TrackBeaconLine

/-! In an ordinary 78-site segment the prefix of length 64−t
still agrees with the unperturbed tile at age t of a crossing.
This gives an idle interval through the final approach. -/
namespace Rule30.TrackBeacon.Line
open HiddenTile Pace Piece
open Ruler (frame)
set_option Elab.async false

set_option maxHeartbeats 6000000 in
theorem stripe : ∀ p : Fin 17,∀ i : Fin 78,
    (body middle p.val).testBit i.val=lane false p.val ↑i.val := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem stretch : ∀ t : Fin 68,
    (table middle t.val).low%2^(64-t.val)=body middle t.val%2^(64-t.val) := by decide +kernel

theorem stable (p i : Nat) (l : i<78) :
    (body middle p).testBit i=lane false p ↑i := by
  have e := stripe ⟨p%17,by omega⟩ ⟨i,l⟩
  dsimp only [body,lane] at e ⊢
  rwa [Nat.mod_mod,clock_mod] at e

theorem along (p q : Nat) (i j : Int) (a : p%17=q%17) (b : i%26=j%26) :
    lane false p i=lane false q j := by
  simp only [lane,clock,a,b]

variable {x : Row} {p m t : Nat} {j : Int}

theorem untouched (h : Cold x j p (Balance.blanks m)) (i : Int)
    (l : j-78*↑m≤i) (e : i<j) : x i=lane false p (i-j) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [Balance.blanks,List.replicate_succ,Cold] at h
    by_cases a : i<j-78
    · have c := ih (j:=j-78) h.2 (by omega) a
      exact c.trans (along _ _ _ _ rfl (by omega))
    have z := h.1 (i-(j-78)).toNat (by change _<78;omega)
    rw [stable p _ (by omega),show j-↑(span middle)+↑(i-(j-78)).toNat=i by
      change j-↑(78:Nat)+_=i;omega] at z
    exact z.trans (along _ _ _ _ rfl (by omega))

theorem still (h : (table middle t).On x j) (l : t<68) (i : Nat) (e : i+t<64) :
    x (j+↑i)=lane false t ↑i := by
  have c := Balance.common l h i (by omega)
  have d := congrArg (fun n : Nat => n.testBit i) (stretch ⟨t,l⟩)
  dsimp only at d
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at d
  simp [show i<64-t by omega] at d
  exact c.trans (d.trans (stable t i (by omega)))

theorem approaching (h : Hot x j (Balance.blanks (m+1))) (l : t<68*m) (i : Int)
    (lo : j-78*↑m-2≤i) (hi : i+↑t≤j-10*↑m-5) :
    frame x t i=lane false t (i-j) := by
  induction m generalizing j x t with
  | zero => omega
  | succ m ih =>
    rw [Balance.blanks,List.replicate_succ] at h
    by_cases far : 68≤t
    · have a := ih (x:=frame x 68) (j:=j-78) (t:=t-68) h.next (by omega) (by omega) (by omega)
      rw [←Ruler.add,show 68+(t-68)=t by omega] at a
      exact a.trans (along _ _ _ _ (by omega) (by omega))
    obtain ⟨c,a⟩ := h.strip t (by change t≤68;omega)
    rw [show phase middle=0 from rfl,Nat.zero_add] at c
    by_cases b : i<j-78
    · have z := untouched (m:=m+1) (p:=t) (j:=j-78) c i (by omega) b
      exact z.trans (along _ _ _ _ rfl (by omega))
    have z := still (j:=j-78) a (by omega) (i-(j-78)).toNat (by omega)
    rw [show j-78+↑(i-(j-78)).toNat=i by omega] at z
    exact z.trans (along _ _ _ _ rfl (by omega))

end Rule30.TrackBeacon.Line
