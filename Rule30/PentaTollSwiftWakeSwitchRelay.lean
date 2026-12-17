import Rule30.PentaTollSwiftWakeSwitchAlarm

/-!
Each relay has an isolated carry at site 7. Two initial rows can
differ at exactly that cell. At a later relay, changing that one
cell is still an admissible packet for the same remaining input,
including its entire western supply. On a suffix of ones this one
diagnostic change reverses every subsequent eligible report.
No such change is part of the ordinary computation.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
open Rule30.Two.Feedback
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

variable {x y : Row} {c : Bool} {w : List Bool} {j : Nat}

def flip7 (x : Row) : Row := fun i => if i=7 then !(x i) else x i

theorem single (x : Row) : flip7 x 7≠x 7 ∧ ∀ i,i≠7 → flip7 x i=x i := by
  simp [flip7]

private theorem packed (c : Bool) (i : Fin 8) :
    (Five.packet (latch (!c))).testBit i.val=
      if i.val=7 then !(Five.packet (latch c)).testBit i.val
      else (Five.packet (latch c)).testBit i.val := by
  decide +revert +kernel

theorem literal (c : Bool) (w : List Bool) : row (!c) w=flip7 (row c w) := by
  funext i
  unfold flip7 row Toll.row
  by_cases l : i<0
  · rw [if_neg (by omega : i≠7),if_pos l,if_pos l]
  rw [if_neg l,if_neg l]
  by_cases e : i<8
  · rw [if_pos e,if_pos e,packed c ⟨i.toNat,by omega⟩]
    simp only
    simp only [show (i.toNat=7)=(i=7) by apply propext;omega]
  rw [if_neg e,if_neg e,if_neg (by omega)]

theorem alternate (h : Ready x c w) : Ready (flip7 x) (!c) w := by
  rw [Ready,placed] at h ⊢
  constructor
  · intro i l
    rw [flip7,if_neg (by omega)]
    exact h.base i l
  intro i l
  rw [flip7,packed c ⟨i,l⟩]
  simp only
  simp only [h.data i l,show (i=7)=((0:Int)+↑i=7) by apply propext;omega]

theorem dropped (w : List Bool) (j k : Nat) :
    Line.bit (w.drop j) k=Line.bit w (j+k) := by
  rw [Line.bit,Line.bit,List.getElem?_drop]

theorem suffix (l : j≤w.length) (k : Nat) :
    program w (3*j+k)=program (w.drop j) k := by
  have width : finish w=3*j+finish (w.drop j) := by
    rw [finish,finish,List.length_drop]
    omega
  have e : Line.bit w ((3*j+k)/3)=Line.bit (w.drop j) (k/3) := by
    rw [dropped,show (3*j+k)/3=j+k/3 by omega]
  unfold program
  simp only [width,show (3*j+k<3*j+finish (w.drop j))=(k<finish (w.drop j)) by apply propext;omega,
    show (3*j+k+1<3*j+finish (w.drop j))=(k+1<finish (w.drop j)) by apply propext;omega,
    show (3*j+k)%3=k%3 by omega,e]

theorem stock (l : j≤w.length) :
    Toll.supply (program w) (3*j)=Toll.supply (program (w.drop j)) 0 := by
  have g (n k : Nat) :
      Toll.build (program w) (3*j+k) n=Toll.build (program (w.drop j)) k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [Toll.build,Toll.build,suffix l,Nat.add_assoc,ih]
  funext i
  have e := g ((-i).toNat/69537+1) 0
  rw [Nat.add_zero] at e
  rw [Toll.supply,Toll.supply,e]

theorem resume (h : Ready x c w) (l : j≤w.length) :
    Ready (run x (time j)) (carry c w j) (w.drop j) := by
  have e := turn h (3*j)
  rw [relay _ _ _ l,show 69537*(3*j)=time j by unfold time;omega,Toll.Ready,stock l] at e
  rw [Ready,placed]
  exact e

theorem overflow (c : Bool) (w : List Bool) (n : Nat) :
    carry c w n=true ↔ c=true ∧ ∀ i,i<n → Line.bit w i=true := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [step,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨⟨a,b⟩,d⟩
      refine ⟨a,fun i l => ?_⟩
      by_cases e : i=n
      · rw [e];exact d
      exact b _ (by omega)
    rintro ⟨a,b⟩
    exact ⟨⟨a,fun i l => b i (by omega)⟩,b n (by omega)⟩

def Open (w : List Bool) (j : Nat) := ∀ i,j≤i → i<w.length → Line.bit w i=true

theorem passes (a : Open w j) (c : Bool) :
    high c (w.drop j)=true ↔ c=true := by
  rw [high,overflow,List.length_drop]
  refine ⟨fun g => g.1,fun g => ⟨g,fun i l => ?_⟩⟩
  rw [dropped]
  exact a _ (by omega) (by omega)

theorem redirect (h : Ready x c w) (l : j≤w.length) (a : Open w j) (t : Nat) :
    let z := run x (time j)
    let allowed := ∃ m,t=date (w.drop j)+139074*m
    (Toll.plate.fires (run z t) ↔ z 7=true ∧ allowed) ∧
    (Toll.plate.fires (run (flip7 z) t) ↔ z 7=false ∧ allowed) := by
  have u := resume h l
  dsimp only
  rw [schedule u,schedule (alternate u),passes a,passes a,(switchAt h j l).1,Bool.not_eq_true']
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem generatedControl (h : Ready x c w) (l : j<w.length) (a : Open w (j+1)) :
    let z := run x (time (j+1))
    (z 7=line x j) ∧
    ((∃ t,Toll.plate.fires (run z t)) ↔ line x j=true) ∧
    ((∃ t,Toll.plate.fires (run (flip7 z) t)) ↔ line x j=false) := by
  have u := resume h (j:=j+1) l
  dsimp only
  rw [ever u,ever (alternate u),passes a,passes a,Bool.not_eq_true',(returned h j l).1,
    (emits h j (by omega)).2.2]
  exact ⟨rfl,Iff.rfl,Iff.rfl⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
