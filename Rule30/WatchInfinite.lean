import Rule30.WatchPatch

/-!
An infinite autonomous version. The period-seven left background
supplies ordinary passes forever. The initial sites 14 and 16
control which output lane changes at every later pass.
-/
namespace Rule30.Watched.Control.Store.Banks.Patch

variable {w : Nat} {a b : Bool}

theorem silent (h : Has w a b) : ¬ alarm.eventually (row w) := by
  rintro ⟨t,p⟩
  exact prior (sustain h t).1 t (by omega) p

theorem row_ports (h : Has w a b) :
    row w 14=a ∧ row w 16=b ∧ row w 3=false ∧ row w 7=false ∧ row w 8=false := by
  obtain ⟨p,q,i,j,k⟩ := ports h
  exact ⟨(Watched.read w 12).trans p,(Watched.read w 14).trans q,(Watched.read w 1).trans i,
    (Watched.read w 5).trans j,(Watched.read w 6).trans k⟩

private theorem snapshot {m q : Bool} (h : Tagged (w <<< 1) m q) :
    showLanes (run (row w) 1) m (!q) := by
  obtain ⟨i,_,u,v,e⟩ := h.signals
  rw [row,run,run,Watched.one _ _ (fun _ => i)]
  exact ⟨(Watched.right 1 _ 6).trans u,(Watched.right 1 _ 2).trans v,
    (Watched.right 1 _ 7).trans e⟩

theorem cycle (h : Has w a b) (n : Nat) :
    let s := row w
    run s (40+8*n) 5=(!a) ∧
    showLanes (run s (41+8*n)) (!a) (!(a ^^ b)) ∧
    showLanes (run s (45+8*n)) (!a) (a ^^ b) := by
  obtain ⟨l,p⟩ := sustain h n
  obtain ⟨j,k⟩ := tick_pair p
  dsimp only
  rw [show 40+8*n=4*(10+2*n) by omega,show 41+8*n=4*(10+2*n)+1 by omega,
    show 45+8*n=4*(10+2*n)+(4+1) by omega,run_add _ _ 1,run_add _ _ (4+1),orbit l,
    run_add _ 4 1,reset _ j]
  refine ⟨?_,snapshot p,?_⟩
  · exact (Watched.right 0 _ 4).trans p.signals.2.1
  simpa using snapshot k

theorem active (h : Has w a b) (n : Nat) :
    let s := row w
    let k : Int := if s 14 then 3 else 8
    let j : Int := if s 14 then 8 else 3
    run s (41+8*n) 7=(!s 14) ∧
    run s (41+8*n) k=(!(s 14 ^^ s 16)) ∧ run s (45+8*n) k=(s 14 ^^ s 16) ∧
    run s (41+8*n) j=true ∧ run s (45+8*n) j=true := by
  obtain ⟨u,v,_⟩ := row_ports h
  obtain ⟨_,⟨m,l,r⟩,⟨_,y,z⟩⟩ := cycle h n
  dsimp only
  rw [u,v]
  cases a <;> simp_all only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,
    if_false,Bool.true_or,Bool.false_or,true_and,and_self]

theorem growth (a b : Bool) (n : Nat) :
    let s := row (bits a b)
    run s (40+8*n) (2+↑(56+8*n))=true ∧
      ∀ i : Nat, 56+8*n<i → run s (40+8*n) (2+↑i)=false := by
  have h : Has (bits a b) a b := encode a b 0
  have p : Top (bits a b) 16 := by
    refine ⟨by cases a <;> cases b <;> decide +kernel,?_⟩
    intro i hi
    have e : bits a b<2^17 := by cases a <;> cases b <;> decide +kernel
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) hi))
  rw [show 40+8*n=4*(10+2*n) by omega,show 56+8*n=16+4*(10+2*n) by omega]
  exact edge_grows p (sustain h n).1

end Rule30.Watched.Control.Store.Banks.Patch
