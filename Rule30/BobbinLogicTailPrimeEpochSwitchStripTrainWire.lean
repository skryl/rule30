import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainSignal
import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainDelivery

/-! Two moving registers with the same exterior, an arbitrary
separation in units of twelve sites and an arbitrary eastern payload. -/
namespace Rule30.WriteChain.Strip.Head.Train

def wire (n : Nat) (a s e d : Bool) (v : Word) :=
  system a s (true::line n (register e d++v))

def channel (x : Row) (i : Int) (v : Word) := ∀j : Nat,x (i+↑j)=atBit v j

private theorem down {x : Row} {i : Int} {v : Word} (h : channel x i v) (n j : Nat) :
    Rule30.run x n (i+↑n+↑j)=atBit (forward v n) (n+j) := by
  induction n generalizing j with
  | zero => simpa [forward,Rule30.run] using h j
  | succ n ih =>
    rw [Rule30.run,Rule30.step,forward,Nat.succ_add,atRaw,atBit,
      show i+↑(n+1:Nat)+↑j-1=i+↑n+↑j by omega,
      show i+↑(n+1:Nat)+↑j+1=i+↑n+↑(j+1+1:Nat) by omega,
      show i+↑(n+1:Nat)+↑j=i+↑n+↑(j+1:Nat) by omega,ih,ih,ih]
    rw [show n+(j+1)=n+j+1 by omega,show n+(j+1+1)=n+j+1+1 by omega]

theorem progress {x : Row} {i : Int} {v : Word} (h : channel x i v) (m : Nat) :
    channel (Rule30.run x (8*m)) (i+8*↑m) (path v m) := by
  induction m with
  | zero => simpa [path,Rule30.run] using h
  | succ m ih =>
    intro j
    rw [Nat.mul_succ,run_add,path,march,bit_drop,
      show i+8*↑(m+1:Nat)+↑j=i+8*↑m+↑(8:Nat)+↑j by omega]
    exact down ih 8 j

theorem ready (n : Nat) (a s e d : Bool) (v : Word) :
    channel (wire n a s e d v) 9 (signal s (line n (register e d++v))) := by
  intro j
  rw [wire,system,field,if_neg (by omega),show ((9:Int)+↑j).toNat=j+9 by omega]
  rfl

theorem transit (m n : Nat) (a s e d : Bool) (v : Word) :
    channel (Rule30.run (wire (m+n) a s e d v) (8*m)) (9+8*↑m)
      (signal s (line n (register e (result e d m)++store e d v m))) := by
  have p := progress (ready (m+n) a s e d v) m
  rw [travel,runningStore] at p
  exact p

theorem arrivalWire (n : Nat) (a s e d : Bool) (v : Word) :
    channel (Rule30.run (wire n a s e d v) (8*(n+1))) (9+8*↑(n+1:Nat))
      ((s ^^ e)::false::store e d v (n+1)) := by
  have h := progress (ready n a s e d v) (n+1)
  rw [contactStore] at h
  exact h

private theorem inside {x : Row} {i : Int} {s : Bool} {v : Word} {n : Nat}
    (h : channel x i (signal s (line n v))) : channel x (i+3+12*↑n) v := by
  intro j
  rw [show i+3+12*↑n+↑j=i+↑((j+12*n)+3:Nat) by omega,h]
  have p := atField v n (↑j)
  rw [field,field,if_neg (by omega),if_neg (by omega),show (↑j:Int).toNat=j by omega,
    show (↑j+12*↑n:Int).toNat=j+12*n by omega] at p
  exact p

theorem receiver (m n : Nat) (a s e d : Bool) (v : Word) :
    channel (Rule30.run (wire (m+n) a s e d v) (8*m)) (12*↑(m+n+1:Nat)-4*↑m)
      (register e (result e d m)++store e d v m) := by
  rw [show (12:Int)*↑(m+n+1:Nat)-4*↑m=9+8*↑m+3+12*↑n by omega]
  exact inside (transit m n a s e d v)

end Rule30.WriteChain.Strip.Head.Train
