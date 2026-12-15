import Rule30.CompassBellApertureSevenDeadline

/-!
The scheduled control uses a finite left patch independent of both
input bits. Its left exterior is alternating for every distance.
-/
namespace Rule30.Watched.Control.Seven.Edge

private theorem align (r : Rail) (p : Pair) (k : Nat) (h : ∀ i,r (i+k)=alternating i)
    (j : Nat) : pairs r p (j+k)=pairs alternating (pairs r p k) j := by
  induction j with
  | zero => rw [Nat.zero_add];rfl
  | succ j ih => rw [Nat.succ_add,pairs,ih,h,pairs]

private theorem joins (p : Pair) (j : Nat) :
    pairs alternating p (j+6)=(alternating j,alternating (j+1)) := by
  induction j with
  | zero => rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide
  | succ j ih =>
    rw [Nat.succ_add,pairs,ih]
    unfold alternating
    rw [show (j+6)%2=j%2 by omega,show (j+1+1)%2=j%2 by omega]
    by_cases e : j%2=0
    · rw [e,show (j+1)%2=1 by omega];rfl
    rw [show j%2=1 by omega,show (j+1)%2=0 by omega];rfl

theorem settled (n d j : Nat) : schedule d n (j+6*n)=alternating j := by
  induction n generalizing d j with
  | zero => rfl
  | succ n ih =>
    rw [schedule,shove,show j+6*(n+1)=j+6+6*n by omega,
      align _ _ _ (ih (d+1)),joins]

def leftSize (n : Nat) := 6*(cutoff n+1)
def inputs (w : List Bool) := (w[0]?.getD false,w[1]?.getD false)

def device (n : Nat) : Encoding where
  left := ⟨[true,false],by decide⟩
  right := ⟨[true,true,true,false,true,true,true,false,true,false,true,true,false,false,true],
    by decide⟩
  start _ := 1-↑(leftSize n)
  data w := List.ofFn (fun i : Fin (leftSize n+15*n+182) =>
    xorRow n (inputs w).1 (inputs w).2 (1-↑(leftSize n)+↑i.val))

theorem outputs (n : Nat) (a b : Bool) (i : Int)
    (p : i≠near n) (q : i≠far n) :
    xorRow n a b i=xorRow n false false i := by
  cases a <;> cases b <;> simp [xorRow,window,pairRow,flip,p,q]

theorem ports (n : Nat) (a b : Bool) :
    xorRow n a b (near n)=(!a) ∧ xorRow n a b (far n)=(!b) := by
  have l : ¬near n≤0 := by unfold near;omega
  have r : ¬far n≤0 := by unfold far;omega
  have d : near n≠far n := by unfold near far;omega
  have u : wall 0 (near n)=true := by
    rw [wall,show (near n%15).toNat=2 by unfold near;omega];rfl
  have v : wall 0 (far n)=true := by
    rw [wall,show (far n%15).toNat=2 by unfold far;omega];rfl
  cases a <;> cases b <;> simp [xorRow,window,pairRow,flip,l,r,d,Ne.symm d,u,v]

set_option maxRecDepth 4096

theorem installation (n : Nat) (w : List Bool) :
    (device n).row w=xorRow n (inputs w).1 (inputs w).2 := by
  let t := leftSize n
  let y := xorRow n (inputs w).1 (inputs w).2
  funext i
  rw [Encoding.row]
  by_cases e : i<1-↑t
  · rw [if_pos (show i<(device n).start w from e),xorRow,window,if_pos (by omega)]
    let k := (-i).toNat-t
    have u : (-i).toNat=k+6*(cutoff n+1) := by unfold k t leftSize at *;omega
    rw [u,settled]
    change (device n).left.read (1-↑t-i-1).toNat=_
    rw [show (1-↑t-i-1).toNat=k by unfold k;omega]
    have a : ∀ z : Fin 2, (device 0).left.read z.val=alternating z.val := by decide +kernel
    have b := a ⟨k%2,by omega⟩
    simpa only [device,Period.read,List.length_cons,List.length_nil,alternating,Nat.mod_mod] using b
  rw [if_neg (show ¬i<(device n).start w from e)]
  change (if h : (i-(1-↑t)).toNat<((device n).data w).length then
      ((device n).data w).get ⟨_,h⟩
    else (device n).right.read ((i-(1-↑t)).toNat-((device n).data w).length))=_
  have l : ((device n).data w).length=t+15*n+182 := List.length_ofFn
  by_cases c : (i-(1-↑t)).toNat<((device n).data w).length
  · rw [dif_pos c]
    simp only [device,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (1-↑(leftSize n):Int)+↑(i-(1-↑t)).toNat=i by unfold t at *;omega]
  rw [dif_neg c,l,xorRow,window,if_neg (by omega)]
  let j := (i-(1-↑t)).toNat-(t+15*n+182)
  have r : pairRow n (inputs w).1 (inputs w).2 i=wall 0 i := by
    have p : i≠near n := by unfold near;omega
    have q : i≠far n := by unfold far;omega
    cases (inputs w).1 <;> cases (inputs w).2 <;> simp [pairRow,flip,p,q]
  rw [r]
  have a : ∀ z : Fin 15,(device 0).right.read z.val=wall 0 (3+↑z.val) := by decide +kernel
  have b := a ⟨j%15,by omega⟩
  change (device 0).right.read j=wall 0 i
  rw [show (device 0).right.read j=(device 0).right.read (j%15) by
    unfold Period.read;congr 1;exact Fin.ext (show j%15=(j%15)%15 by omega)]
  rw [b,wall,wall,show ((3+↑(j%15):Int)%15).toNat=(i%15).toNat by unfold j;omega]

theorem wired (n : Nat) (a b : Bool) :
    alarm.eventually ((device n).row [a,b]) ↔ a≠b := by
  rw [installation]
  change alarm.eventually (xorRow n a b) ↔ _
  have h := exclusive n a b
  by_cases e : a=b
  · rw [if_pos e] at h
    exact iff_of_false h (fun u => u e)
  rw [if_neg e] at h
  exact iff_of_true ⟨_,h.1⟩ e

end Rule30.Watched.Control.Seven.Edge
