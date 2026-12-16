import Rule30.PentaTollEastStrikeGridFifoCyclicSimulation
import Rule30.HiddenTileSirenWest

/-! Terminate a finite number of full Grid slots in a protected 14-tick
field. Every west preimage differs from a fixed 728-period stock only
on a finite interval. The field supplies literal highs on every later
slot boundary. It excludes all shifted positive Grid alarms. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Anchor
open HiddenTile
open Routing.Op (LeftEq)
open ForwardLoom.B75
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

def stock : Row := Fir.view (Siren.field 0) 88

def cut (d : Nat) : Int := Siren.base d-88

def encode (f : List Bool → Row) (d m : List Bool → Nat) : Encoding where
  left := Siren.period
  right := ⟨[false],by decide⟩
  start w := cut (d w)
  data w := List.ofFn fun j : Fin ((m w:Int)-cut (d w)).toNat =>
    f w (cut (d w)+↑j.val)

variable {x y : Row} {t d n : Nat}

theorem back (y : Row) (s r : Nat) (h : Siren.Before (run y r) 0 (s+r)) :
    Siren.Before y (-64*↑r) s := by
  induction r generalizing y s with
  | zero => simpa using h
  | succ r ih =>
    rw [Nat.add_comm r,run_add,show s+(1+r)=s+1+r by omega] at h
    have a : Siren.Before (Rule30.step y) (-64*↑r) (s+1) := ih _ _ h
    rw [show -64*↑(r+1:Nat)= -64*↑r-64 by omega]
    exact Siren.earlier a (by omega)

theorem initial (h : LeftEq (run x d) stock) (a : d%14=0)
    (i : Int) (l : i<cut d) : x i=Siren.period.read (cut d-i-1).toNat := by
  have z : Siren.Before (run (Fir.view x (-88)) d) 0 (0+d) := by
    intro j b
    rw [Fir.view_run,Fir.view,h _ (by omega),stock,Fir.view,show (88:Int)+(-88+j)=j by omega,
      Siren.same (t:=0+d) (s:=0) (by omega)]
  have v := back _ _ _ z
  unfold cut at l ⊢
  have u := v (88+i) (by unfold Siren.base at l;omega)
  rw [Fir.view,show (-88:Int)+(88+i)=i by omega] at u
  rw [u,show Siren.base d-88-i-1=Siren.base d-(88+i)-1 by omega,Siren.aligned _ _ (by omega)]

theorem installed {f : List Bool → Row} {dates m : List Bool → Nat} (w : List Bool)
    (h : LeftEq (run (f w) (dates w)) stock) (a : dates w%14=0)
    (e : ∀j,(m w:Int)≤j → f w j=false) :
    (encode f dates m).row w=f w := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  split
  · exact (initial h a _ ‹_›).symm
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show cut (dates w)+↑(i-cut (dates w)).toNat=i by omega]
  rename_i high
  simp only [List.length_ofFn] at high
  rw [e _ (by omega)]
  simp [Period.read]

theorem field (h : LeftEq x stock) (t : Nat) (i : Int) (l : i<0) :
    run x t i=Siren.field t (88+i) := by
  have s : Siren.Ready (Fir.view x (-88)) := by
    intro j b
    rw [Fir.view,h _ (by omega),stock,Fir.view,show (88:Int)+(-88+j)=j by omega]
  have e := Siren.runs s t (88+i) (by omega)
  rwa [Fir.view_run,Fir.view,show (-88:Int)+(88+i)=i by omega] at e

theorem high (h : LeftEq x stock) (k : Nat) : run x (524288*k) (-1)=true := by
  rw [field h _ _ (by decide),show (88:Int)+(-1)=87 by decide,(Siren.last _).1,
    decide_eq_true (by omega)]

theorem quiet (h : LeftEq x stock) (t : Nat) : ¬Sparse.taps x t := by
  have f : ∀s : Fin 14, ¬∀i : Fin 8,Siren.field (s.val+(82+505*i.val)) (-793)=true :=
    by decide +kernel
  intro g
  apply f ⟨t%14,by omega⟩
  intro i
  have z := g.2 i
  rw [field h _ _ (by decide),show (88:Int)+Strike.site= -793 by decide,
    Siren.same (s:=t%14+(82+505*i.val)) (by omega)] at z
  exact z

theorem last {a : Bool} (z : Sparse.Zone (run x 69537) a)
    (h : LeftEq (run x 524288) stock) (l : t<524288) (p : Sparse.probe x t) :
    t=70515 ∧ a=true := by
  obtain ⟨w,b⟩ := p
  by_cases e : t<69537
  · have := (Sparse.primary z (by omega) (by omega) b).1
    omega
  by_cases v : t<182767
  · exact Sparse.primary z (by omega) v w
  by_cases u : t<505633
  · have := Sparse.secondary z (by omega) u w
    have := Sparse.secondary z (by omega) (by omega) b
    omega
  apply False.elim
  apply quiet h (t+113211-524288)
  rwa [←Sparse.shift,show 524288+(t+113211-524288)=t+113211 by omega]

theorem locate {events : Nat → Bool}
    (z : ∀k,k<n → Sparse.Zone (run (run x (524288*k)) 69537) (events k))
    (h : LeftEq (run x (524288*n)) stock) (p : Sparse.probe x t) :
    ∃k,k<n ∧ t=524288*k+70515 ∧ events k=true := by
  by_cases e : t<524288*n
  · let k := t/524288
    have l : k<n := by unfold k;omega
    have v : Sparse.probe (run x (524288*k)) (t%524288) := by
      rw [Sparse.probe,←Sparse.shift,←Sparse.shift,←Nat.add_assoc,
        show 524288*k+t%524288=t by unfold k;omega]
      exact p
    have u : t%524288=70515 ∧ events k=true := by
      by_cases b : k+1<n
      · have y := z _ b
        rw [Nat.mul_succ,run_add] at y
        exact Sparse.window (z k l) y (by omega) v
      rw [show n=k+1 by omega,Nat.mul_succ,run_add] at h
      exact last (z k l) h (by omega) v
    exact ⟨k,l,by unfold k at *;omega,u.2⟩
  apply False.elim
  apply quiet h (t-524288*n)
  rw [←Sparse.shift,Nat.add_sub_of_le (by omega)]
  exact p.1

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Anchor
