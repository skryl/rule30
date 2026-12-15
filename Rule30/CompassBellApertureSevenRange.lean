import Rule30.CompassBellApertureSevenMove

/-!
The entire suffix after the disturbance is free. A finite cone
transfers the certified integer calculation to any actual row.
-/
namespace Rule30.Watched.Control.Seven.Edge

def reach (n : Nat) := 67+15*n

theorem appendHigh (n k : Nat) :
    train n (stone+2^67*k)=train n stone+2^reach n*k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [train,train,ih,extend,extend,Motion.prepend,Motion.prepend,Nat.mul_add,
      ←Nat.add_assoc,←Nat.mul_assoc,←Nat.pow_add,
      show reach (n+1)=15+reach n by unfold reach;omega]

theorem range {n x : Nat} (h : x%2^reach n=train n stone) :
    First (row x) (70*n) := by
  let k := x/2^reach n
  have a : x=train n (stone+2^67*k) := by
    rw [appendHigh,←h,Nat.mod_add_div]
  rw [a]
  exact delay (by rw [Nat.add_mul_mod_self_left];rfl) _

theorem cone {s r : Row} {m : Nat} (h : ∀ i : Int,i≤m → s i=r i)
    (t : Nat) (i : Int) (l : i+t≤m) : run s t i=run r t i := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem localFirst {s r : Row} {m t : Nat} (h : ∀ i : Int,i≤m → s i=r i)
    (l : t<m) (a : First r t) : First s t := by
  have e (j : Nat) (g : j≤t) : alarm.fires (run s j) ↔ alarm.fires (run r j) := by
    rw [Watched.alarm_iff,Watched.alarm_iff,cone h _ 0 (by omega),cone h _ 1 (by omega)]
  exact ⟨(e _ (Nat.le_refl _)).mpr a.1,fun i q u => a.2 i q ((e i (by omega)).mp u)⟩

def capture (s : Row) (m : Nat) := pack (List.ofFn (fun i : Fin m => s (1+↑i.val)))

theorem captured (s : Row) (m j : Nat) (l : j<m) :
    (capture s m).testBit j=s (1+↑j) := by
  rw [capture,pack_bit,List.getElem?_eq_getElem (by simpa using l)]
  simp only [List.getElem_ofFn,Option.getD_some]

theorem bounded (n : Nat) : train n stone<2^reach n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [train,extend,Motion.prepend,show reach (n+1)=15+reach n by unfold reach;omega,
      Nat.pow_add];omega

theorem persistent {n : Nat} {s : Row}
    (h : ∀ i : Int,i≤0 → s i=wall 0 i)
    (p : ∀ j : Nat,j<reach n → s (1+↑j)=(train n stone).testBit j) :
    First s (70*n) := by
  let m := reach n+70*n
  have z : Match (capture s m) (train n stone) (reach n) := by
    intro i l
    exact (captured s m i (by unfold m;omega)).trans (p i l)
  have v := z.clip
  rw [Nat.mod_eq_of_lt (bounded n)] at v
  apply localFirst (m:=m) _ (by unfold m reach;omega) (range v)
  intro i l
  by_cases e : i≤0
  · rw [row,left _ _ e,h i e]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [row,right,captured _ _ _ (by omega)]

end Rule30.Watched.Control.Seven.Edge
