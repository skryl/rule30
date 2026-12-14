import Rule30.QuickAlarm

/-!
Storage on the right grows by exactly eight bits per round for any
word with a terminal one. The full update is injective.
-/
namespace Rule30.Quick

open Watched (Top Short pack)

theorem grows {x k : Nat} (h : Top x k) (n : Nat) :
    Top (word x n) (k+8*n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [word,Nat.mul_succ,←Nat.add_assoc]
    suffices ∀ t, Top (sweep (word x n) t) (k+8*n+t) from this 8
    intro t
    induction t with
    | zero => exact ih
    | succ t a => exact a.tick _

private theorem backward {x y : Nat} (t : Nat) (h : sweep x t=sweep y t) : x=y := by
  induction t with
  | zero => exact h
  | succ t ih =>
    let u := sweep x t
    let v := sweep y t
    let b := u.log2+v.log2+1
    have a : Short u b := fun i hi => Watched.short u i (by unfold b at hi;omega)
    have c : Short v b := fun i hi => Watched.short v i (by unfold b at hi;omega)
    apply ih
    exact (Watched.peel_sound (y:=sweep x (t+1)) (c:=clock t) (fun _ => rfl) a).symm.trans
      ((congrArg (fun z => Watched.peel z b) h).trans
        (Watched.peel_sound (c:=clock t) (fun _ => rfl) c))

theorem faithful {x y : Nat} (n : Nat) (h : word x n=word y n) : x=y := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (backward 8 h)

def load (w : List Bool) := pack (true::true::w)

theorem ready (w : List Bool) : Ready (load w) := by
  unfold Ready load
  rw [Watched.following _ _ 0,Watched.first_bit,Watched.first_bit];simp

def code : Encoding where
  left := ⟨[true,false,true,true,true,true,true],by decide⟩
  right := ⟨[false],by decide⟩
  start _ := -7
  data w := true::true::false::true::false::true::false::true::true::true::w

private theorem left_tail (j : Nat) (h : 8≤j) : code.left.read (j-8)=wall 0 j := by
  have e : ∀ r : Fin 7, code.left.read r.val=(trace (8+r.val)).testBit 0 := by decide
  rw [wall,slot,if_neg (by omega)]
  have p : code.left.read (j-8)=code.left.read ((j-8)%7) := by
    unfold Period.read
    congr 1
    exact Fin.ext (show (j-8)%7=(j-8)%7%7 by omega)
  rw [p]
  exact e ⟨(j-8)%7,by omega⟩

theorem encoded (w : List Bool) : code.row w=row (load w) := by
  funext i
  by_cases lt : i< -7
  · rw [Encoding.row,if_pos (show i<code.start w from lt),row,left _ _ (by omega)]
    rw [show (code.start w-i-1).toNat=(-i).toNat-8 by change (-7-i-1).toNat=_;omega]
    exact left_tail _ (by omega)
  by_cases le : i≤0
  · obtain ⟨j,rfl,hj⟩ : ∃ j : Nat, i= -↑j ∧ j<8 := ⟨(-i).toNat,by omega,by omega⟩
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | 7 => rfl
    | _+8 => omega
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Encoding.row,if_neg (show ¬1+↑j<code.start w from lt),row,right,load,Watched.pack_bit]
  rw [show (1+↑j-code.start w).toNat=j+8 by change (1+↑j-(-7:Int)).toNat=_;omega]
  by_cases h : j+8<(code.data w).length
  · rw [dif_pos h]
    rw [←show ((code.data w)[j+8]?).getD false=(code.data w).get ⟨j+8,h⟩ by
      rw [List.getElem?_eq_getElem h];rfl]
    simp [code]
  rw [dif_neg h,List.getElem?_eq_none (by simp [code] at *;omega)]
  simp [code,Period.read]

theorem data (w : List Bool) (i : Nat) :
    code.row w (3+↑i)=w[i]?.getD false := by
  rw [encoded,row,show (3:Int)+↑i=1+↑(i+1+1:Nat) by omega,right,load,Watched.following,
    Watched.following,Watched.pack_bit]

theorem high (w : List Bool) (n : Nat) :
    let x := run (code.row (w++[true])) (8*n)
    x (3+↑(w.length+8*n))=true ∧ ∀ j>w.length+8*n, x (3+↑j)=false := by
  have h : Top (load (w++[true])) (w.length+2) :=
    Watched.terminated (true::true::w)
  have e := grows h n
  rw [encoded,(ready _).round,row]
  refine ⟨?_,?_⟩
  · rw [show (3:Int)+↑(w.length+8*n:Nat)=1+↑(w.length+2+8*n:Nat) by omega,right]
    exact e.1
  intro j hj
  rw [show (3:Int)+↑j=1+↑(j+2:Nat) by omega,right]
  exact e.2 _ (by omega)

theorem accepts (w : List Bool) : alarm.eventually (code.row w) ↔ Halts next done (load w) := by
  rw [encoded,(ready _).correct]

end Rule30.Quick
