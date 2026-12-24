import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainAligned

/-! For each consecutive pair of ranks schedule a fresh sender
and an acquisition on the receiver. A four-tick adjustment, if
needed, switches the receiver to the rising transition without
changing the odd parity of its command. Alignment then gives
a sensitive pair with common old target. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

def lag (n : Nat) := Phase.Arc.distance (site n) (site (n+1))

def stable (n : Nat) := start n+width n+2

def earliest (n t : Nat) := max t (stable (n+1))+4

def pick (n t : Nat) := first n (lag n) (earliest n t) 8

def choose (n s : Nat) := if full (n+1) (s+lag n) then s+4 else s

def delay (n s : Nat) := adjust n (choose n s+lag n)

def pivot (n t : Nat) := pick n t+delay n (pick n t)

def launch (n t : Nat) := choose n (pick n t)+delay n (pick n t)

def after (n t : Nat) := launch n t+lag n

structure Timing (n t s u v : Nat) : Prop where
  settled : stable (n+1)+4≤s
  earlier : t+4≤s
  bound : s<earliest n t+8+width n
  adjustment : u=s ∨ u=s+4
  distance : v=u+lag n
  before : full (n+1) v=false
  operation : demand (n+1) v=true
  result : full (n+1) (v+1)=true
  source : full n s=true
  concrete : ∃w : Nat,w<count n ∧ clean n v w=true

theorem readyAt (n t : Nat) : ready (n+1)≤earliest n t := by
  unfold earliest stable start
  omega

theorem orient (n s : Nat) (l : ready (n+1)≤s) (d : demand (n+1) (s+lag n)=true) :
    let u := choose n s
    (u=s ∨ u=s+4) ∧ full (n+1) (u+lag n)=false ∧ demand (n+1) (u+lag n)=true := by
  dsimp only [choose]
  cases y : full (n+1) (s+lag n) with
  | false => simp [y,d]
  | true =>
    simp only [if_true]
    rw [show s+4+lag n=s+lag n+4 by omega,
      polarity _ _ (by omega),regular _ _ (by omega),d,y]
    simp

private theorem shifted (n t s : Nat) (g : earliest n t≤s) (b : s<earliest n t+8)
    (p : full n s=true) (h : demand (n+1) (s+lag n)=true) :
    Timing n t (s+delay n s) (choose n s+delay n s) (choose n s+delay n s+lag n) := by
  have a := Nat.le_trans (readyAt n t) g
  have f := Nat.le_trans (earlier n) a
  obtain ⟨k,c,e⟩ := orient n _ a h
  have z : ready (n+1)≤choose n s+lag n := by omega
  obtain ⟨x,⟨y,d⟩,q⟩ := aligned n _ z c e
  change delay n s≤width n at x
  change delay n s=8*y at d
  rw [show choose n s+delay n s+lag n=choose n s+lag n+delay n s by omega]
  have i : full (n+1) (choose n s+lag n+delay n s)=false := by rw [d,eighth _ _ _ z,c]
  have j : demand (n+1) (choose n s+lag n+delay n s)=true := by rw [d,eighthDemand _ _ _ z,e]
  have h1 : stable (n+1)+4≤s := Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 4) g
  have h2 : t+4≤s := Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 4) g
  refine ⟨by omega,by omega,by omega,by omega,by omega,i,j,?_,?_,q⟩
  · rw [successive _ _ (by omega),i,j]
    rfl
  rw [d,eighth _ _ _ f,p]

theorem timing (n t : Nat) : Timing n t (pivot n t) (launch n t) (after n t) := by
  obtain ⟨g,b,p,h⟩ := timed n _ (lag n) (readyAt n t)
  exact shifted n t _ g b p h

def resume : Nat → Nat
  | 0 => 0
  | n+1 => after n (resume n)+5

def leaveAt (n : Nat) := launch n (resume n)

def arrive (n : Nat) := after n (resume n)

theorem common (n : Nat) : Timing n (resume n) (pivot n (resume n)) (leaveAt n) (arrive n) :=
  timing n (resume n)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
