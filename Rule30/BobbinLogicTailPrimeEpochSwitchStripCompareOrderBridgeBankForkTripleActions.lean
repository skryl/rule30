import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFlight

/-! The newly written third bit controls a second writable cell.
The operations on that cell are clear and invert. Each takes the
result of the previous tick as its data. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
open Carrier (ray)
open Clock (Returns)
set_option maxRecDepth 1700
set_option maxHeartbeats 1600000

def mode (q r s : Bool) : Nat → Bool
  | 0 => s ^^ farBit q r
  | 1 => s ^^ farBit q r ^^ q
  | _ => s ^^ nearBit q r

def initial (q r s : Bool) := s && !nearBit q r

def applyMode (a b : Bool) := a && !b

def latch (q r s : Bool) : Nat → Bool
  | 0 => initial q r s
  | v+1 => applyMode (mode q r s v) (latch q r s v)

private theorem seeds : ∀q r s : Bool,
    word (program q r s) (524+16) 404=word (program q r s) 524 404 ∧
    (evolve (program q r s) 524).testBit 403=initial q r s ∧
    (evolve (program q r s) 522).testBit 401=true ∧
    word (program q r s) (522+16) 402=word (program q r s) 522 402 := by decide +kernel

theorem initialized (q r s : Bool) (k : Nat) :
    get q r s 401 (visit k)=true ∧ get q r s 403 (visit k+2)=initial q r s := by
  obtain ⟨a,b,c,d⟩ := seeds q r s
  have h : Returns (device q r s) 403 524 16 := returns a
  have g : Returns (device q r s) 401 522 16 := returns d
  rw [get,get,visit,show 522+16*k+2=524+16*k by omega,
    g.times k (↑(401:Nat)) (by decide),h.times k (↑(403:Nat)) (by decide),device,atRay,atRay]
  exact ⟨c,b⟩

private theorem localGate {x : Row} {t : Nat}
    (a : ray x t 399=false) (b : ray x t 401=true) :
    ray x (t+1) 401=true ∧
    ray x (t+2) 403=applyMode (ray x t 400) (ray x (t+1) 403) := by
  have h : ray x (t+1) 401=true := by
    rw [Carrier.advance,show (401:Int)-2=399 by decide,a,b,localRule,Bool.or_true]
    rfl
  refine ⟨h,?_⟩
  rw [show t+2=t+1+1 by omega,Carrier.advance,show (403:Int)-2=401 by decide,h,
    show (403:Int)-1=402 by decide,Carrier.advance x t 402,
    show (402:Int)-2=400 by decide,show (402:Int)-1=401 by decide,b]
  exact (show ∀a b c : Bool,localRule true (localRule a true c) b=applyMode a b by decide) _ _ _

theorem command (q r s : Bool) (k v : Nat) (l : v<3) :
    get q r s 400 (visit k+(v+1))=mode q r s v := by
  have f := results q r s k
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl
  · exact f.1
  · exact f.2.1
  exact f.2.2.1

theorem execution (q r s : Bool) (k v : Nat) (l : v≤3) :
    get q r s 403 (visit k+2+v)=latch q r s v := by
  have high (w : Nat) (a : w≤3) : get q r s 401 (visit k+w)=true := by
    induction w with
    | zero => exact (initialized q r s k).1
    | succ w ih =>
      rw [←Nat.add_assoc]
      exact (localGate (x:=device q r s) (t:=visit k+w)
        (signals q r s k w (by omega)).2 (ih (by omega))).1
  induction v with
  | zero => exact (initialized q r s k).2
  | succ v ih =>
    have e : get q r s 403 (visit k+(v+1)+2)=applyMode
        (get q r s 400 (visit k+(v+1))) (get q r s 403 (visit k+(v+1)+1)) :=
      (localGate (x:=device q r s) (t:=visit k+(v+1))
        (signals q r s k (v+1) (by omega)).2 (high _ l)).2
    rw [show visit k+2+(v+1)=visit k+(v+1)+2 by omega,e,command _ _ _ _ _ l,
      show visit k+(v+1)+1=visit k+2+v by omega,ih (by omega),latch]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
