import Rule30.ReturnLoop

namespace Rule30.Reflect
open MotionDriver

/-- A finite input patch between fixed tails, once a preperiod and
period of this program's finite feedback machine have been found. -/
def encoding (u : List Cmd) (a p : Nat) (hp : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => seed u false (8-a-i.val)),by
    rw [List.length_ofFn];exact hp⟩
  right := ⟨[false],by decide⟩
  start _ := 9-a
  data w := List.ofFn fun i : Fin (a+13) => seed u (w.head?.getD false) (9-a+i.val)

private theorem wrap {u : List Cmd} {a p : Nat} (hp : 0<p)
    (e : ∀ i : Int, i≤8-a → seed u false (i-p)=seed u false i) (n : Nat) :
    seed u false (8-a-n)=seed u false (8-a-↑(n%p)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<p
    · rw [Nat.mod_eq_of_lt small]
    let j := n-p
    have h : j+p=n := Nat.sub_add_cancel (by omega)
    have k : n%p=j%p := by
      have f := Nat.add_mod_right j p
      rw [h] at f
      exact f
    rw [show (8:Int)-a-n=8-a-j-p by omega,e _ (by omega),ih j (by omega),k]

theorem physical (u : List Cmd) (a p : Nat) (hp : 0<p)
    (e : ∀ b, (∀ i : Int, i≤8-a → seed u b (i-p)=seed u b i) ∧
      ∀ i : Int, 21<i → seed u b i=false) (w : List Bool) :
    (encoding u a p hp).row w=seed u (w.head?.getD false) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [←wrap hp (e false).1,show (8:Int)-a-↑(9-(a:Int)-i-1).toNat=i by omega]
    cases w.head?.getD false
    · rfl
    exact (independent _ _ (by omega)).symm
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [(e _).2 _ (by omega)]
  simp [Period.read]

theorem has_encoding (u : List Cmd) :
    ∃ a p : Nat, ∃ hp : 0<p, a+p≤(startup reflect (build u)).state.count ∧
      ∀ w, (encoding u a p hp).row w=seed u (w.head?.getD false) := by
  obtain ⟨a,p,hp,bd,e⟩ := tail u
  exact ⟨a,p,hp,bd,physical u a p hp e⟩

end Rule30.Reflect
