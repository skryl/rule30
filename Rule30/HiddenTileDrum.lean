import Rule30.Simulation

/-! A 13-site field moves one site west every seven ticks.
The field is free of 11001 at every phase. -/
namespace Rule30.HiddenTile.Drum

def word : Nat → Nat
  | 0 => 7185
  | 1 => 1594
  | 2 => 2891
  | 3 => 2425
  | 4 => 3855
  | 5 => 401
  | _ => 4859

def lane (q : Nat) (i : Int) := (word q).testBit ((i+3)%13).toNat
def move (q : Nat) : Int := if q=6 then 1 else 0
def field (t : Nat) (i : Int) := lane (t%7) (i+↑(t/7))
def alarm : Detector := ⟨-4,[true,true,false,false,true],by decide⟩
def Mark (x : Row) (i : Int) :=
  x (i-4)=true ∧ x (i-3)=true ∧ x (i-2)=false ∧ x (i-1)=false ∧ x i=true

theorem firing {x : Row} : alarm.fires x ↔ Mark x 0 := by
  constructor
  · intro p
    exact ⟨p ⟨0,by decide⟩,p ⟨1,by decide⟩,p ⟨2,by decide⟩,p ⟨3,by decide⟩,p ⟨4,by decide⟩⟩
  rintro ⟨a,b,c,d,e⟩ ⟨i,l⟩
  change i<5 at l
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | 4 => exact e
  | n+5 => omega

set_option maxHeartbeats 2000000 in
theorem checked : ∀ q : Fin 7, ∀ i : Fin 13,
    step (lane q.val) i.val=lane ((q.val+1)%7) (↑i.val+move q.val) ∧
    ¬Mark (lane q.val) i.val := by
  unfold Mark
  decide +kernel

theorem repeatLane (q : Nat) {i j : Int} (h : i%13=j%13) : lane q i=lane q j := by
  unfold lane;rw [show (i+3)%13=(j+3)%13 by omega]

theorem applyLane {q : Nat} (l : q<7) (i : Int) :
    step (lane q) i=lane ((q+1)%7) (i+move q) ∧ ¬Mark (lane q) i := by
  let k := (i%13).toNat
  have g : (↑k:Int)%13=i%13 := by unfold k;omega
  obtain ⟨p,v⟩ := checked ⟨q,l⟩ ⟨k,by unfold k;omega⟩
  change step (lane q) k=lane ((q+1)%7) (↑k+move q) at p
  change ¬Mark (lane q) k at v
  constructor
  · rw [step,repeatLane q (i:=i-1) (j:=↑k-1) (by omega),
      repeatLane q g.symm,repeatLane q (i:=i+1) (j:=↑k+1) (by omega),
      repeatLane _ (i:=i+move q) (j:=↑k+move q) (by omega)]
    exact p
  rw [Mark,repeatLane q (i:=i-4) (j:=↑k-4) (by omega),
    repeatLane q (i:=i-3) (j:=↑k-3) (by omega),
    repeatLane q (i:=i-2) (j:=↑k-2) (by omega),
    repeatLane q (i:=i-1) (j:=↑k-1) (by omega),repeatLane q g.symm]
  exact v

theorem advance (t : Nat) : step (field t)=field (t+1) := by
  funext i
  have h := (applyLane (q:=t%7) (by omega) (i+↑(t/7))).1
  rw [step,field,field,field,field,show i-1+↑(t/7)=i+↑(t/7)-1 by omega,
    show i+1+↑(t/7)=i+↑(t/7)+1 by omega,
    show i+↑((t+1)/7)=i+↑(t/7)+move (t%7) by unfold move;split <;> omega,
    show (t+1)%7=(t%7+1)%7 by omega]
  exact h

theorem quiet (t : Nat) : ¬Mark (field t) 0 := by
  rw [Mark,field,field,field,field,field]
  simp only [Int.zero_add]
  rw [show (0:Int)-4+↑(t/7)=↑(t/7)-4 by omega,show (0:Int)-3+↑(t/7)=↑(t/7)-3 by omega,
    show (0:Int)-2+↑(t/7)=↑(t/7)-2 by omega,show (0:Int)-1+↑(t/7)=↑(t/7)-1 by omega]
  exact (applyLane (q:=t%7) (by omega) (↑(t/7))).2

end Rule30.HiddenTile.Drum
