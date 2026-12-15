import Rule30.CompassBellApertureSevenFeedback

/-!
A finite patch between two fixed backgrounds. In each installation
only sites 15n+1037 and 15n+1052 depend on the two input bits.
-/
namespace Rule30.Watched.Control.Seven.Edge

private theorem anchor (r : Rail) (p : Pair) (k : Nat) (h : ∀ i,r (i+k)=alternating i)
    (j : Nat) : pairs r p (j+k)=pairs alternating (pairs r p k) j := by
  induction j with
  | zero => rw [Nat.zero_add];rfl
  | succ j ih => rw [Nat.succ_add,pairs,ih,h,pairs]

private theorem finishPairs (p : Pair) (j : Nat) :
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


def Tail (r : Rail) (n : Nat) := ∀ j,r (j+6*n)=alternating j

theorem Tail.grow {r : Rail} {n : Nat} (h : Tail r n) (b : Bool) :
    Tail (shove r b) (n+1) := by
  intro j
  rw [shove,show j+6*(n+1)=j+6+6*n by omega,anchor _ _ _ h,finishPairs]

theorem away (inv : Bool) : Tail (selector inv) 54 := by
  have g (cs : List Bool) : Tail (FeedRail.rewind cs terminal) (1+cs.length) := by
    induction cs with
    | nil => exact Tail.grow (r:=alternating) (n:=0) (fun _ => rfl) false
    | cons b cs ih => exact ih.grow b
  have u := g (turns inv)
  rw [show (turns inv).length=53 by simp [turns]] at u
  exact u

theorem past (n d : Nat) (inv : Bool) : Tail (delayRail (selector inv) d n) (n+54) := by
  induction n generalizing d with
  | zero => exact away inv
  | succ n ih =>
    rw [delayRail,show n+1+54=n+54+1 by omega]
    exact (ih _).grow _

def reserve (n : Nat) := 6*(readTime n+54)

def shell (n t : Nat) (f : List Bool → Row) : Encoding where
  left := (device 0).left
  right := (device 0).right
  start _ := 1-↑t
  data w := List.ofFn (fun i : Fin (1052+15*n+t) =>
    f w (1-↑t+↑i.val))

def receiver (n : Nat) (inv : Bool) :=
  shell n (reserve n) (fun w => circuit n (inputs w).1 (inputs w).2 inv)

theorem unchanged (n : Nat) (inv a b : Bool) (i : Int)
    (p : i≠literalA n) (q : i≠literalB n) :
    circuit n a b inv i=circuit n false false inv i := by
  cases a <;> cases b <;> simp [circuit,paste,panel,flip,p,q]

theorem literalPorts (n : Nat) (inv a b : Bool) :
    circuit n a b inv (literalA n)=(!a) ∧ circuit n a b inv (literalB n)=(!b) := by
  have l : ¬literalA n≤0 := by unfold literalA;omega
  have r : ¬literalB n≤0 := by unfold literalB;omega
  have d : literalA n≠literalB n := by unfold literalA literalB;omega
  have u : wall 0 (literalA n)=true := by
    rw [wall,show (literalA n%15).toNat=2 by unfold literalA;omega];rfl
  have v : wall 0 (literalB n)=true := by
    rw [wall,show (literalB n%15).toNat=2 by unfold literalB;omega];rfl
  cases a <;> cases b <;> simp [circuit,paste,panel,flip,l,r,d,Ne.symm d,u,v]

theorem leftEnd (n : Nat) (inv a b : Bool) (j : Nat) :
    circuit n a b inv (-↑(j+reserve n:Nat))=alternating j := by
  rw [circuit,paste,if_pos (by omega),show (- -↑(j+reserve n:Nat):Int).toNat=j+reserve n by omega]
  exact past (readTime n) 0 inv j

theorem rightEnd (n : Nat) (inv a b : Bool) (i : Int) (l : literalB n<i) :
    circuit n a b inv i=wall 0 i := by
  have p : i≠literalA n := by unfold literalB at l;unfold literalA;omega
  have q : i≠literalB n := by omega
  rw [unchanged n inv a b i p q,circuit,paste,if_neg (by unfold literalB at l;omega)]
  rfl

set_option maxRecDepth 4096

theorem shell_eq (n t : Nat) (f : List Bool → Row) (w : List Bool)
    (lh : ∀ k : Nat,f w (-↑(k+t:Nat))=alternating k)
    (rh : ∀ i : Int,literalB n<i → f w i=wall 0 i) :
    (shell n t f).row w=f w := by
  funext i
  rw [Encoding.row]
  by_cases e : i<1-↑t
  · rw [if_pos (show i<(shell n t f).start w from e)]
    let k := (-i).toNat-t
    have g : i= -↑(k+t:Nat) := by unfold k;omega
    have y := lh k
    rw [←g] at y
    rw [y]
    change (shell n t f).left.read (1-↑t-i-1).toNat=_
    rw [show (1-↑t-i-1).toNat=k by unfold k;omega]
    have a : ∀ z : Fin 2, (device 0).left.read z.val=alternating z.val := by decide +kernel
    have b := a ⟨k%2,by omega⟩
    simpa only [shell,device,Period.read,List.length_cons,List.length_nil,alternating,Nat.mod_mod] using b
  rw [if_neg (show ¬i<(shell n t f).start w from e)]
  change (if h : (i-(1-↑t)).toNat<((shell n t f).data w).length then
      ((shell n t f).data w).get ⟨_,h⟩
    else (shell n t f).right.read ((i-(1-↑t)).toNat-((shell n t f).data w).length))=_
  have l : ((shell n t f).data w).length=1052+15*n+t := List.length_ofFn
  by_cases c : (i-(1-↑t)).toNat<((shell n t f).data w).length
  · rw [dif_pos c]
    simp only [shell,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (1-↑t:Int)+↑(i-(1-↑t)).toNat=i by omega]
  rw [dif_neg c,l,rh _ (by unfold literalB;omega)]
  let j := (i-(1-↑t)).toNat-(1052+15*n+t)
  have a : ∀ z : Fin 15,(device 0).right.read z.val=wall 0 (3+↑z.val) := by decide +kernel
  have b := a ⟨j%15,by omega⟩
  change (device 0).right.read j=wall 0 i
  rw [show (device 0).right.read j=(device 0).right.read (j%15) by
    unfold Period.read;congr 1;exact Fin.ext (show j%15=(j%15)%15 by omega)]
  rw [b,wall,wall,show ((3+↑(j%15):Int)%15).toNat=(i%15).toNat by unfold j;omega]

theorem mounted (n : Nat) (inv : Bool) (w : List Bool) :
    (receiver n inv).row w=circuit n (inputs w).1 (inputs w).2 inv :=
  shell_eq n (reserve n) (fun u => circuit n (inputs u).1 (inputs u).2 inv) w
    (leftEnd n inv _ _) (rightEnd n inv _ _)

theorem programmed (n : Nat) (a b inv : Bool) :
    Result ((receiver n inv).row [a,b]) ((a ^^ b) ^^ inv) (readTime n+53) := by
  rw [mounted]
  exact decision n a b inv

end Rule30.Watched.Control.Seven.Edge
