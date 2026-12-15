import Rule30.DoubleRelayChoiceIndex

/-!
A decoder for the whole finite computation, including the stop/sink
decision. At every intermediate Rule 30 tick between checkpoints it
returns none. The observer uses only the current row, supplied with
any finite right bound for its support.
-/
namespace Rule30.Two.Choice.Index
open Packet Plan.Packed Recurrent Recurrent.Line
open Feedback (input)

private theorem finalBits (v w g : Bool) :
    let u := evolve (checkWord v w g) 8
    u.testBit 3=v ∧ u.testBit 10=(!w) ∧ u.testBit 87=g := by
  decide +revert +kernel

theorem completion {r : Row} {n x y d : Nat} {g : Bool} (a : Ready r n x y g d) :
    let z := run (board r n d) 8
    let c := center n d
    z (c-8)=decide (x≠0) ∧ z (c-1)=decide (y≠0) ∧ z (c+76)=g := by
  have q := (a.command.append a.legal.data).after (m:=100) 8 (by decide)
  obtain ⟨p,h,u⟩ := finalBits (decide (x≠0)) (decide (y=0)) g
  dsimp only
  rw [show center n d-8=center n d+(-8) by omega,show center n d-1=center n d+(-1) by omega,
    positioned,positioned,positioned]
  refine ⟨(q 3 (by decide)).symm.trans p,
    ((q 10 (by decide)).symm.trans h).trans ?_,(q 87 (by decide)).symm.trans u⟩
  simp

def result (g : Bool) : Config PC := ⟨if g then .sink else .stop,0,0⟩

def count (k s : Nat) := 4*k+(s-4)

def sample (z : Row) (c : Int) (k s : Nat) : Option (Nat × Config PC) :=
  if s=0 ∨ s=5 ∨ s=6 ∨ s=7 then some (count k s,decode z c)
  else if s=8 ∧ z (c-8)=false ∧ z (c-1)=false then some (count k s,result (z (c+76)))
  else none

def current (z : Row) (b : Nat) : Option (Nat × Config PC) :=
  let (m,t) := read z b
  sample z (6*m-480*(t/1040)) (t/1040) (t%1040)

def state (x y : Nat) (g : Bool) (i : Nat) :=
  iterateSource (Two.step program) (entry x y g) i

private theorem add (q : Config PC) (i j : Nat) :
    iterateSource (Two.step program) q (i+j)=
      iterateSource (Two.step program) (iterateSource (Two.step program) q i) j := by
  induction i generalizing q with
  | zero => simp [iterateSource]
  | succ i ih => rw [Nat.succ_add,iterateSource,ih,iterateSource]

theorem start (x y : Nat) (g : Bool) (k : Nat) (h : k≤max x y) :
    state x y g (4*k)=entry (x-k) (y-k) (pointer x y g k) := by
  unfold state
  induction k with
  | zero => simp [iterateSource,pointer]
  | succ k ih =>
    rw [Nat.mul_succ,add,ih (by omega),lap _ _ _ (by omega),phase_succ _ _ _ _ (by omega),
      show x-(k+1)=x-k-1 by omega,show y-(k+1)=y-k-1 by omega]

def due (n k s : Nat) := s=0 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∧ k=n
instance (n k s : Nat) : Decidable (due n k s) := by unfold due;infer_instance

private theorem observe {r : Row} {n x y d i j k s : Nat} {g f : Bool}
    (a : Ready r n i j f d)
    (q : state x y g (4*k)=entry i j f) :
    sample (run (board r n d) s) (center n d) k s=
      if due (k+n) k s then some (count k s,state x y g (count k s)) else none := by
  have h : state x y g (count k s)=
      iterateSource (Two.step program) (entry i j f) (s-4) := by
    unfold state at *
    rw [count,add,q]
  rw [h]
  obtain ⟨v,w,u,p⟩ := a.recover
  by_cases e : s=0 ∨ s=5 ∨ s=6 ∨ s=7
  · rw [sample,if_pos e,if_pos (show due (k+n) k s by unfold due;omega)]
    rcases e with e|e|e|e
    · rw [e,run,v];rfl
    · rw [e,w,show 5-4=1 by decide,iterateSource,issue];rfl
    · rw [e,u,show 6-4=1+1 by decide,iterateSource,issue,iterateSource,tested];rfl
    rw [e,p,show 7-4=2+1 by decide,iterateSource,issue,iterateSource,tested,iterateSource,spent];rfl
  rw [sample,if_neg e]
  by_cases es : s=8
  · obtain ⟨l,m,b⟩ := completion a
    rw [es,l,m,b]
    have eq := a.exactSize
    by_cases z : n=0
    · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
      rw [if_pos (by decide),if_pos (show due (k+n) k 8 by unfold due;omega)]
      cases f <;> rfl
    rw [if_neg (by simp;omega),if_neg (show ¬due (k+n) k 8 by unfold due;omega)]
  rw [if_neg (fun h => es h.1),if_neg (show ¬due (k+n) k s by unfold due;omega)]

/-- Exact source index and complete current configuration, or no
instruction, at every tick through the stop/sink decision. -/
theorem exact (x y : Nat) (g : Bool) {t b : Nat}
    (ht : t≤1040*max x y+8) (hb : tag (extent x y)+t≤b) :
    let k := t/1040
    let s := t%1040
    current (run (encoding.row (input x y g)) t) b=
      if due (max x y) k s then some (count k s,state x y g (count k s)) else none := by
  let k := t/1040
  let s := t%1040
  have h : k≤max x y := by unfold k;omega
  obtain ⟨v,w⟩ := (initialized x y g).atPass k h
  rw [launch,current,recover x y g ht hb]
  change sample (run (tape x y g) t) (6*↑(extent x y)-480*↑k) k s=_
  have shift : run (tape x y g) t=
      run (board (frame (seed x y g) (80*k)) (max x y-k) (padding x y)) s := by
    conv => lhs;arg 2;rw [show t=1040*k+s by unfold k s;omega]
    rw [run_add,tape,w]
  rw [shift,show 6*↑(extent x y)-480*↑k=center (max x y-k) (padding x y) by
    unfold center extent distance;omega]
  have a := observe (s:=s) v (start x y g k h)
  rw [show k+(max x y-k)=max x y by omega] at a
  exact a

private theorem agreeLast {z w : Row} {b : Nat}
    (a : ∀ i : Nat, i≤b → z i=w i) :
    last z b=last w b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [last,last,a _ (by omega),ih (fun i h => a i (by omega))]

private theorem short (z : Row) (b : Nat) : last z b≤b := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih => rw [last];split <;> omega

/-- A symmetric finite crop suffices. The values outside the crop
can even be chosen adversarially. -/
theorem bounded (x y : Nat) (g : Bool) {t b : Nat} {w : Row}
    (ht : t≤1040*max x y+8) (hb : tag (extent x y)+t≤b)
    (a : ∀ i : Int, -(b:Int)≤i → i≤b → w i=run (tape x y g) t i) :
    current w b=current (run (tape x y g) t) b := by
  let z := run (tape x y g) t
  let m := extent x y
  have p : read w b=read z b := by
    have h (n : Nat) (l : n≤b) : last w n=last z n :=
      agreeLast (fun i hi => a i (by omega) (by omega))
    have := short z b
    simp only [read,h b (by omega),h (last z b/2) (by omega)]
  have l : read z b=(m,t) := recover x y g ht hb
  let c : Int := 6*↑m-480*↑(t/1040)
  have geom : 18*m+138+t≤b := by unfold tag at hb;unfold m;omega
  have floor : 0≤c := by
    have q : t+64≤6*m := by have := room x y;unfold m;omega
    unfold c;omega
  have lft : -(b:Int)≤c-1520*↑(bound c)-13 := by unfold bound c;omega
  have rgt : c+560*↑(bound c)+75≤b := by unfold bound c;omega
  have e : decode w c=decode z c := local_decode (fun i u v => a i (by omega) (by omega))
  change current w b=current z b
  rw [current,current,p,l]
  change sample w c _ _=sample z c _ _
  simp only [sample,e,a (c-8) (by omega) (by omega),a (c-1) (by omega) (by omega),
    a (c+76) (by omega) (by unfold c;omega),z]

end Rule30.Two.Choice.Index
