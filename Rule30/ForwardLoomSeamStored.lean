import Rule30.ForwardLoomSeamWait

/-! At the same ordinary tick and fixed station the two physical
histories have the very same unread train. The second has one
extra 0001 waiting behind all the unread data and the k previous
copies. A single ray keeps the distinction forever. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def unreadAfter (j d l : Nat) := zeros (d-j)++true::List.replicate l true

theorem stored_core {u : Word} {n : Nat} (h : Prefix u true n)
    (v : Word) {m : Nat} (l : (u++true::v).length≤m) :
    let t := readTime u+1
    let x := run (seed (u++false::v)) t
    let y := changeOne x
    decode (run x 15) m=entry false v n ∧
      decode (run y 15) m=entry true v (n+1) ∧
      returned (run y 15)=loop := by
  have z (b : Bool) : run (run (seed (u++b::v)) (readTime u+1)) 15=
      frameAt (u++[b]) v := by
    rw [←run_add,frameAt,seen,List.append_assoc,List.singleton_append,
      show readTime u+1+15=20*(u++[b]).length by simp [readTime];omega]
  have a (b : Bool) : ((u++[b])++v).length≤m := by simpa using l
  have p := h.snoc (b:=false) rfl
  have q := h.snoc (b:=true) rfl
  dsimp only
  rw [h.edit,show (!false)=true by decide,z,z,p.before,q.before,p.recovered _ (a false),q.recovered _ (a true)]
  have k := (h.ordinary (v:=true::v) rfl rfl).1
  rw [←z,←run_add,show readTime u+1+15=date u.length by unfold readTime date shift;omega]
  exact ⟨rfl,rfl,k⟩

theorem stored (k j d l m : Nat) (h : j≤d) (g : k+2*d+l+3≤m) :
    let x := run (seed (laterInput k d l)) (contact k j)
    let y := changeOne x
    let v := unreadAfter j d l
    decode (run x 15) m=entry false v k ∧
      decode (run y 15) m=entry true v (k+1) ∧
      returned (run y 15)=loop := by
  rw [splitAt k j d l h,show contact k j=readTime (streak k j)+1 by
    rw [contact,readTime,streak_length];omega]
  have l' : (revised k j d l).length≤m := by rw [(lengths k j d l h).2];exact g
  exact stored_core (arrives k j) _ l'

theorem separate (x : Row) (s : Nat) :
    East (run x s) (run (changeOne x) s) (1+↑s) ∧
      run x s (1+↑s)≠run (changeOne x) s (1+↑s) := by
  have a : East x (changeOne x) 1 := by
    intro i l
    rw [changeOne,if_neg (by omega)]
  have b : x 1≠changeOne x 1 := by simp [changeOne]
  exact ⟨(a.flight s).1,mt (a.flight s).2.mp b⟩

end Rule30.ForwardLoom.Seam
