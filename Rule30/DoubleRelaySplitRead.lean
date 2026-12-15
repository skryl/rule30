import Rule30.DoubleRelaySplitControl

/-!
Two opposed searches on the present row. The rightmost western
one gives Y and the clock phase. At the second instruction the
two gate outputs supply the preceding X test and choose the PC.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
open Contact (distance)

def western (x : Row) (k : Nat) := distance (fun j => x (38-j)) k
def east (x : Row) (k : Nat) := distance (fun j => x (j+1)) k
def second (d : Nat) := decide (d%512=1 ∨ d%512=510)

def inspect (x : Row) (k : Nat) : Config PC :=
  let d := western x k
  let y := (d+2)/512
  if second d then
    if x 17 ^^ x 20 then ⟨.last,0,y⟩
    else ⟨.second,east x k/512,y⟩
  else start (distance x k/512) y

variable {x : Row} {r y k : Nat}

theorem Ready.westMark (h : Ready x r y) : x (19-512*(y:Int))=true := by
  rw [h.west _ (by unfold line;omega),bank,Contact.place,Int.sub_add_cancel,
      (Balance.loaded y) _ (by decide)]
  rfl

private theorem atWest {d : Nat} (a : x (18-d)=true)
    (b : ∀ i : Nat, i<d → x (18-i)=false) (ok : d≤k) : western x k=d := by
  apply Contact.find (e:=ok)
  · rwa [show 38-(20+(d:Int))=18-d by omega]
  intro i hi
  rw [show 38-(20+(i:Int))=18-i by omega]
  exact b _ hi

theorem Ready.left (h : Ready x r y) (ok : 512*y+1≤k) :
    western x k=(if y=0 then 0 else 512*y-1) ∧
    western (run x 1) k=(if y=0 then 1 else 512*y-2) := by
  cases y with
  | zero =>
    constructor
    · apply atWest _ _ (by simp)
      · exact h.yZero _ (by decide) (by decide)
      intro i hi
      simp at hi
    apply atWest _ _ (by simp;omega)
    · exact h.gates.1
    intro i hi
    rw [show i=0 by simp at hi;omega]
    exact h.gates.2.1
  | succ y =>
    simp only [Nat.succ_ne_zero,if_false]
    constructor
    · apply atWest _ _ (by omega)
      · rw [show (18:Int)-↑(512*(y+1)-1:Nat)=19-512*↑(y+1:Nat) by omega,h.westMark]
      intro i hi
      exact h.blank _ (by omega) (by unfold line;omega)
    apply atWest _ _ (by omega)
    · rw [run,run,Rule30.step,
          show (18:Int)-↑(512*(y+1)-2:Nat)-1=19-512*↑(y+1:Nat) by omega,h.westMark,
          h.blank _ (by omega) (by unfold line;omega),h.blank _ (by omega) (by unfold line;omega)]
      rfl
    intro i hi
    rw [run,run,Rule30.step,h.blank _ (by omega) (by unfold line;omega),
        h.blank _ (by omega) (by unfold line;omega),h.blank _ (by omega) (by unfold line;omega)]
    rfl

theorem Ready.right (h : Ready x r y) (ok : 512*r≤k) :
    distance x k=512*r := by
  apply Contact.find _ _ ok
  · rw [show 20+↑(512*r:Nat)=line r by unfold line;omega,h.mark]
  intro i hi
  exact h.blank _ (by omega) (by unfold line;omega)

theorem Ready.more (h : Ready x (r+1) y) (ok : 512*(r+1)≤k) :
    east (run x 1) k=512*r+510 := by
  have g := h.front 1 (by omega)
  apply Contact.find (e:=by omega)
  · rw [show 20+↑(512*r+510:Nat)+1=line (r+1)-↑(1:Nat) by unfold line;omega,g.1]
  intro i hi
  exact g.2 _ (by omega) (by unfold line;omega)

theorem Ready.read (h : Ready x r y) (a : 512*r≤k) (b : 512*y+1≤k) :
    inspect x k=start r y ∧ inspect (run x 1) k=exit r y := by
  obtain ⟨w,v⟩ := h.left b
  have p : second (western x k)=false ∧ (western x k+2)/512=y := by
    rw [w,second]
    split <;> exact ⟨decide_eq_false (by omega),by omega⟩
  have q : second (western (run x 1) k)=true ∧ (western (run x 1) k+2)/512=y := by
    rw [v,second]
    split <;> exact ⟨decide_eq_true (by omega),by omega⟩
  constructor
  · simp only [inspect,p.1,p.2,Bool.false_eq_true,if_false,h.right a,show 512*r/512=r by omega]
  have e : (run x 1 17 ^^ run x 1 20)=decide (r=0) := by
    rw [h.gates.1,h.gates.2.2.2.1]
    cases decide (r=0) <;> cases decide (y=0) <;> rfl
  simp only [inspect,q.1,q.2,if_true,e]
  cases r with
  | zero => rfl
  | succ r =>
    rw [h.more a,show (512*r+510)/512=r by omega]
    rfl

theorem observed (r y i k : Nat) (a : i≤r) (b : i≤y) (u : 512*r≤k) (v : 512*y+1≤k) :
    inspect (run (seed r y) (512*i)) k=start (r-i) (y-i) ∧
    inspect (run (seed r y) (512*i+1)) k=exit (r-i) (y-i) := by
  rw [run_add]
  exact (live r y i a b).read (by omega) (by omega)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
