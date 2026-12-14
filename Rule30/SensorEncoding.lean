import Rule30.SensorOrbit

namespace Rule30.Sensor

def encoding (a : Bool) (k p : Nat) (hp : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => wire a (k+i.val)),by
    rw [List.length_ofFn];exact hp⟩
  right := ⟨[false],by decide⟩
  start _ := 1-k
  data w := List.ofFn fun i : Fin (k+4+w.length) => seed a w (1-k+i.val)

private theorem wrap {a : Bool} {k p : Nat} (hp : 0<p)
    (e : ∀ i≥k, wire a (i+p)=wire a i) (n : Nat) :
    wire a (k+n)=wire a (k+n%p) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<p
    · rw [Nat.mod_eq_of_lt small]
    let j := n-p
    have h : j+p=n := Nat.sub_add_cancel (by omega)
    have u := Nat.add_mod_right j p
    rw [h] at u
    rw [show k+n=k+j+p by omega,e _ (by omega),ih j (by omega),u]

theorem physical (a : Bool) (k p : Nat) (hp : 0<p)
    (e : ∀ i≥k, wire a (i+p)=wire a i) (w : List Bool) :
    (encoding a k p hp).row w=seed a w := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [←wrap hp e,seed,if_pos (by omega)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [seed,if_neg (by omega),if_neg (by omega),List.getElem?_eq_none (by omega)]
  simp [Period.read]

theorem has_encoding (a : Bool) :
    ∃ k p : Nat, ∃ hp : 0<p, k+p≤(device a).state.count ∧
      ∀ w, (encoding a k p hp).row w=seed a w := by
  obtain ⟨k,p,hp,bd,e⟩ := (device a).periodic
  exact ⟨k,p,hp,bd,physical _ _ _ hp e⟩

end Rule30.Sensor
