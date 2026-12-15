import Rule30.PortRemoteChain
import Rule30.WatchHeadMuxCausal

/-!
A NAND made from two raw bits travels left and chooses a write.
The entire HeadMux tape is supplied by the opposite side of a
blank interval. This version continues forever with a fixed left
background. Only the two remote operands are literal input cells.
-/
namespace Rule30.PortWrite.Remote.Flight
open Packet Routing PhaseReader PhaseReader.Memory.Route Strip
open HeadMux (Card)

def ticks (k : Nat) := 16*k
def packet (a b : Bool) := 1+2*a.toNat+4*b.toNat
def carrier (p : Bool) := 3+8*p.toNat
def cards (ds : List Card) (c d : Bool) := Card.pair c d :: ds

/-- The 2N zeros are exactly the strip needed to handle the N ticks. -/
def drift (k : Nat) : Op := ⟨ticks k,2*ticks k,0,0⟩

def target (ds : List Card) (c d : Bool) : Row :=
  fun i => HeadMux.tape (cards ds c d) (i-2)

def stored (k : Nat) (ds : List Card) (c d : Bool) :=
  (drift k).load (target ds c d)

def raw (k : Nat) (ds : List Card) (a b c d : Bool) : Row := fun j =>
  if j<0 then stored k ds c d j else (packet a b).testBit j.toNat

def seed (k : Nat) (ds : List Card) (a b c d : Bool) :=
  atSite (raw k ds a b c d) (-(ticks k:Int))

def board (k : Nat) (ds : List Card) (a b c d : Bool) :=
  atSite (run (seed k ds a b c d) (ticks k)) 2

/-- A single-cell diagnostic after the packet has computed its NAND. -/
def flipped (k : Nat) (ds : List Card) (a b c d : Bool) :=
  toggle (run (seed k ds a b c d) 3) (ticks k)

def other (k : Nat) (ds : List Card) (a b c d : Bool) :=
  atSite (run (flipped k ds a b c d) (ticks k-3)) 2

variable (k : Nat) (ds : List Card) (a b c d : Bool)

private theorem protected_gap : Protected (drift k) := by
  intro x y _ h j hj
  apply light_cone
  intro i _ hi
  exact h i (by simp only [drift] at hi;omega)

private theorem compiled :
    (drift k).Present (stored k ds c d) ∧
    Same ((drift k).turn (stored k ds c d)) (target ds c d) 0 :=
  Banks.loaded (protected_gap k) (target ds c d)

theorem left (i : Int) (hi : i<0) :
    run (seed k ds a b c d) (ticks k) i=target ds c d i := by
  rw [seed,PhaseReader.shift]
  refine Eq.trans ?_ ((compiled k ds c d).2 i hi)
  simp only [Op.turn,drift,show -(ticks k:Int)+i=i+ticks k-↑(2*ticks k:Nat) by omega]
  apply light_cone
  intro j _ h
  exact if_pos (by omega)

theorem gap :
    Wave.Front 4 (seed k ds a b c d) (ticks k) (ticks k) (packet a b) := by
  constructor
  · intro j lo hi
    have h := (compiled k ds c d).1 (j+ticks k).toNat (by simp only [drift];omega)
    simp only [drift,Nat.zero_testBit] at h
    rw [seed,atSite,raw,if_pos (by omega),show -(ticks k:Int)+j=
      -↑(2*ticks k:Nat)+↑(j+ticks k).toNat by omega]
    exact h.symm
  intro i _
  rw [seed,atSite,raw,if_neg (by omega),show
    (-(ticks k:Int)+(ticks k+↑i)).toNat=i by omega]

theorem literals :
    let x := seed k ds a b c d
    x (ticks k)=true ∧ x (ticks k+1)=a ∧ x (ticks k+2)=b ∧
    (∀ i : Int, ticks k+2<i → x i=false) := by
  have h := (gap k ds a b c d).word
  refine ⟨?_,?_,?_,?_⟩
  · exact (h 0 (by decide)).symm.trans (by cases a <;> cases b <;> decide)
  · exact (h 1 (by decide)).symm.trans (by cases a <;> cases b <;> decide)
  · exact (h 2 (by decide)).symm.trans (by cases a <;> cases b <;> decide)
  intro i hi
  rw [seed,atSite,raw,if_neg (by omega)]
  have bound : packet a b < 2^3 := by cases a <;> cases b <;> decide
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega)))

theorem independent (i : Int) (ha : i≠ticks k+1) (hb : i≠ticks k+2) :
    seed k ds a b c d i=seed k ds false false c d i := by
  by_cases l : i<ticks k
  · simp only [seed,atSite,raw,if_pos (by omega : -(ticks k:Int)+i<0)]
  by_cases eq : i=ticks k
  · rw [eq,(literals k ds a b c d).1,(literals k ds false false c d).1]
  rw [(literals k ds a b c d).2.2.2 _ (by omega),
      (literals k ds false false c d).2.2.2 _ (by omega)]

variable (hk : 0<k)
include hk

theorem launch : Wave.Front 4 (run (seed k ds a b c d) 3)
    (↑(ticks k:Nat)-3) (ticks k-3) (carrier (address a b)) := by
  have h := (gap k ds a b c d).after 3 (by unfold ticks;omega)
  rw [show Wave.incoming 4 (packet a b) 3=carrier (address a b) by
      cases a <;> cases b <;> decide] at h
  exact h

theorem write : run (seed k ds a b c d) 3 (ticks k)=address a b := by
  have e := (launch k ds a b c d hk).word 3 (by decide)
  rw [show (ticks k:Int)-3+↑(3:Nat)=ticks k by omega] at e
  exact e.symm.trans (by cases a <;> cases b <;> decide)

private theorem changed : Wave.Front 4 (flipped k ds a b c d)
    (↑(ticks k:Nat)-3) (ticks k-3) (carrier (!(address a b))) := by
  have h := launch k ds a b c d hk
  constructor
  · intro j lo hi
    rw [flipped,toggle,if_neg (by omega)]
    exact h.gap j lo hi
  intro j hj
  rw [flipped,toggle,← h.word j hj]
  have e (u : Bool) (i : Fin 4) :
      (carrier (!u)).testBit i.val =
        if i.val=3 then !(carrier u).testBit i.val else (carrier u).testBit i.val := by
    decide +revert +kernel
  simpa only [show (ticks k:Int)-3+↑j=ticks k ↔ j=3 by omega] using e (address a b) ⟨j,hj⟩

private theorem landing {x : Row} {p : Bool}
    (h : Wave.Front 4 x (↑(ticks k:Nat)-3) (ticks k-3) (carrier p)) :
    Has (run x (ticks k-3)) 0 4 (carrier (!p)) := by
  have l : 3≤ticks k := by unfold ticks;omega
  have e (i : Nat) : Wave.incoming 4 (carrier p) (1+2*i)=carrier (!p) := by
    induction i with
    | zero => cases p <;> decide
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Wave.incoming_add,ih]
      cases p <;> decide
  have q := (h.after (ticks k-3) (by omega)).word
  have odd : ticks k-3=1+2*((ticks k-4)/2) := by unfold ticks;omega
  rwa [show (ticks k:Int)-3-↑(ticks k-3:Nat)=0 by omega,
       show Wave.incoming 4 (carrier p) (ticks k-3)=carrier (!p) by rw [odd,e]] at q

omit hk in
private theorem loaded {x : Row} {p : Bool}
    (lo : Same x (target ds c d) 0) (hi : Has x 0 4 (carrier p)) :
    HeadMux.Loaded (atSite x 2) p (cards ds c d) := by
  have cmd := (HeadMux.supply (ds:=cards ds c d) (x:=HeadMux.tape (cards ds c d))
    (fun _ _ => rfl)).1
  change Has (HeadMux.tape (cards ds c d)) (-24) 24 (HeadMux.code (.pair c d)) at cmd
  constructor
  · intro i h
    change i<2 at h
    rw [atSite,Int.zero_add,show (2:Int)+↑i=0+↑(i+2:Nat) by omega,← hi _ (by omega)]
    rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> cases p <;> decide
  intro i h
  rw [atSite]
  by_cases l : i< -2
  · rw [lo _ (by omega),target,show 2+i-2=i by omega]
  rcases show i= -2 ∨ i= -1 by omega with rfl|rfl
  · exact (hi 0 (by decide)).symm.trans (Eq.trans
      (by cases c <;> cases d <;> cases p <;> decide) (cmd 22 (by decide)))
  exact (hi 1 (by decide)).symm.trans (Eq.trans
    (by cases c <;> cases d <;> cases p <;> decide) (cmd 23 (by decide)))

/-- Both runs carry exactly the same full tape, including the infinite
periodic supply of default commands at the far end. -/
theorem handoff :
    HeadMux.Loaded (board k ds a b c d) (a && b) (cards ds c d) ∧
    HeadMux.Loaded (other k ds a b c d) (address a b) (cards ds c d) := by
  have clean := landing k hk (launch k ds a b c d hk)
  have l : 3≤ticks k := by unfold ticks;omega
  rw [← run_add,show 3+(ticks k-3)=ticks k by omega,address,Bool.not_not] at clean
  have edit := landing k hk (changed k ds a b c d hk)
  rw [Bool.not_not] at edit
  refine ⟨loaded ds c d (left k ds a b c d) clean,loaded ds c d ?_ edit⟩
  intro j hj
  refine Eq.trans ?_ (left k ds a b c d j hj)
  have e : run (seed k ds a b c d) (ticks k)=run (run (seed k ds a b c d) 3) (ticks k-3) := by
    rw [← run_add,show 3+(ticks k-3)=ticks k by omega]
  rw [e]
  apply light_cone
  intro i _ hi
  exact if_neg (by omega)

/-- Arbitrary operation number, including the periodic continuation. -/
theorem chain (i : Nat) :
    let cs := cards ds c d
    Relay.Event (board k ds a b c d) i (HeadMux.card cs i)
      (HeadMux.address (a && b) cs i) ∧
    Relay.Event (other k ds a b c d) i (HeadMux.card cs i)
      (HeadMux.address (address a b) cs i) :=
  ⟨Relay.loaded_event (handoff k ds a b c d hk).1 i,
   Relay.loaded_event (handoff k ds a b c d hk).2 i⟩

omit hk in
theorem site (t : Nat) (i : Int) :
    run (board k ds a b c d) t i =
      run (seed k ds a b c d) (ticks k+t) (2+i) := by
  rw [board,PhaseReader.shift,← run_add]

omit hk in
theorem edited_site (t : Nat) (i : Int) :
    run (other k ds a b c d) t i =
      run (flipped k ds a b c d) (ticks k-3+t) (2+i) := by
  rw [other,PhaseReader.shift,← run_add]

/-- Following the launch in the physical, unedited row. The cell
changed by the first write controls the second write. -/
theorem select :
    let x := seed k ds a b c d
    let n := ticks k
    let w := run x 3 n
    w = !(x (n+1) && x (n+2)) ∧
    run x n (-15)=c ∧ run x n (-17)=d ∧
    run x (n+12) (-3)=(c ^^ w) ∧ run x (n+12) (-5)=(d ^^ !w) ∧
    run x (n+16) (-5)= !(if w then c else d) ∧
    run x (n+28) (-12)=run x (n+16) (-5) := by
  have q := (chain k ds a b c d hk 0).1
  have r := (chain k ds a b c d hk 1).1.used
  obtain ⟨l,h,_,_,u,v,_,s⟩ := q
  simp only [site,HeadMux.address,HeadMux.card,List.drop_zero,cards,
    HeadMux.current,HeadMux.Card.a,HeadMux.Card.b,HeadMux.writeA,HeadMux.writeB]
    at l h u v s r
  dsimp only
  rw [write k ds a b c d hk,(literals k ds a b c d).2.1,
      (literals k ds a b c d).2.2.1,address,Bool.not_not]
  refine ⟨rfl,l,h,u,v,s.trans ?_,r.trans s.symm⟩
  rw [HeadMux.selected]
  cases a <;> cases b <;> rfl

/-- The diagnostic flip changes a later pair of writes exactly when
all the earlier records have unequal bits. -/
theorem control (i : Nat) :
    let x := board k ds a b c d
    let y := other k ds a b c d
    let t := 16*i+12
    (run x t (-6-8*i) ≠ run y t (-6-8*i) ↔ HeadMux.pass (cards ds c d) i) ∧
    (run x t (-5-8*i) ≠ run y t (-5-8*i) ↔ HeadMux.pass (cards ds c d) i) ∧
    (run x t (-7-8*i) ≠ run y t (-7-8*i) ↔ HeadMux.pass (cards ds c d) i) := by
  obtain ⟨x,y⟩ := chain k ds a b c d hk i
  have ne : (a && b) ≠ address a b := by cases a <;> cases b <;> decide
  have xa (z p q : Bool) : HeadMux.writeA z p ≠ HeadMux.writeA z q ↔ p≠q := by
    decide +revert +kernel
  have xb (z p q : Bool) : HeadMux.writeB z p ≠ HeadMux.writeB z q ↔ p≠q := by
    decide +revert +kernel
  dsimp only
  rw [x.used,y.used,x.newA,y.newA,x.newB,y.newB,xa,xb,HeadMux.signals]
  simp only [and_iff_right ne,iff_self,and_self]

theorem forever (i : Nat) :
    let x := board k [] a b false true
    let y := other k [] a b false true
    let t := 16*i+12
    run x t (-6-8*i) ≠ run y t (-6-8*i) ∧
    run x t (-5-8*i) ≠ run y t (-5-8*i) ∧
    run x t (-7-8*i) ≠ run y t (-7-8*i) := by
  have p : HeadMux.pass (cards [] false true) i := by
    intro j _
    cases j <;> simp [HeadMux.card,cards,HeadMux.current,HeadMux.Card.a,HeadMux.Card.b]
  obtain ⟨e,f,g⟩ := control k [] a b false true hk i
  exact ⟨e.mpr p,f.mpr p,g.mpr p⟩

omit hk in
private theorem undo {x : Row} {m : Nat}
    (h : Same (HeadMux.board x k) HeadMux.ground (HeadMux.stop m)) :
    Same x HeadMux.ground (HeadMux.stop (m+k)) := by
  induction k generalizing m with
  | zero => rwa [HeadMux.board_zero] at h
  | succ k ih =>
    rw [HeadMux.board_succ,HeadMux.view_end _ .pad] at h
    have q := ih (HeadMux.reverse (d:=.pad) h)
    rwa [show m+(k+1)=m+1+k by omega]

def limit (k m : Nat) : Int := 2+8*k+HeadMux.stop (m+k)

/-- The inverse operation changes only a finite prefix of the standard
1784-cell left background. The right background is blank by literals. -/
theorem tail (j : Int) (hj : j<limit k (ds.length+1)) :
    seed k ds a b c d j=HeadMux.ground (j-2-8*k) := by
  let x := atSite (seed k ds a b c d) (2+8*k)
  have eq : HeadMux.board x k=board k ds a b c d := by
    funext i
    simp only [x,HeadMux.board,board,atSite,front,PhaseReader.shift,ticks]
    congr 1
    omega
  have h : Same (HeadMux.board x k) HeadMux.ground (HeadMux.stop (ds.length+1)) := by
    rw [eq]
    intro i hi
    exact ((handoff k ds a b c d hk).1.rest i (by unfold HeadMux.stop at hi;omega)).trans
      (HeadMux.fixed (cards ds c d) i hi)
  have q := undo k h (j-2-8*k) (by unfold limit at hj;omega)
  rwa [show x=atSite (seed k ds a b c d) (2+8*k) by rfl,atSite,
    show 2+8*(k:Int)+(j-2-8*k)=j by omega] at q

omit hk in
theorem fixed_phase (q : Nat) (j : Int) (hj : j<limit (1+223*q) (ds.length+1)) :
    seed (1+223*q) ds a b c d j=HeadMux.ground (j-10) := by
  have small : j-10 < -938 := by unfold limit HeadMux.stop at hj;omega
  have e (u : Nat) : HeadMux.ground (j-10-1784*u)=HeadMux.ground (j-10) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [show j-10-1784*↑(u+1:Nat)=j-10-1784*u-1784 by omega,
        HeadMux.periodic _ (by omega),ih]
  rw [tail _ ds a b c d (by omega) j hj,show j-2-8*↑(1+223*q:Nat)=j-10-1784*q by omega,e]

end Rule30.PortWrite.Remote.Flight
