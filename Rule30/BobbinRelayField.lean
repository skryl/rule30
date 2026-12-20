import Rule30.BobbinRelayGate

/-!
Shift the incoming strips to the gate's contact phase. Shift each
template separately, then take disjoint intervals. No input letters
are combined by this construction, even at the seams. The first
incoming opcode is always N, leaving the actual head to compute
the first trial.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Gate
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def cut (k : Nat) := edge k+64012
def slotAt (j : Int) := slot (j-64012)
def op (b : Bool) (k : Nat) := if k=0 then false else b
def field (b : Bool) (k : Nat) := run (template (op b k) k) 64012
def track (w : Word) : Row := fun j => field (letter w (slotAt j-1)) (slotAt j) j
def board (w : Word) (p q : Bool) := Gate.load (track w) p q
def model (b : Bool) (k : Nat) (p q : Bool) := Gate.load (field b k) p q
def stream (w : Word) (p q : Bool) := (p && q)::w

variable {w v : Word} {k a d t : Nat} {p q : Bool} {j : Int}

theorem cutoff (k : Nat) : cut k=2225-208611*↑k := by rw [cut,address];omega

theorem rightOf (b : Bool) (h : cut k<j) : field b k j=Tag.start true j := by
  apply light_cone (x:=template (op b k) k) (y:=Tag.base)
  intro i l _
  exact outside (by unfold cut at h;omega) _

theorem indexAt (k : Nat) : slotAt (cut k)=k := by
  rw [slotAt,cut,Int.add_sub_cancel,selected]

theorem separate (w v : Word) (p q a b : Bool) (k : Nat) :
    board w p q (cut (k+1))=board v a b (cut (k+1)) ↔ letter w k=letter v k := by
  have h : cut (k+1)<2550 := by rw [cutoff];omega
  rw [board,board,Gate.load,Gate.load,if_pos h,if_pos h,track,track,indexAt,Nat.add_sub_cancel]
  have z := (Lanes.right (k+1)).after 64012
  have e : field true (k+1) (cut (k+1))≠field false (k+1) (cut (k+1)) := z.1
  cases letter w k <;> cases letter v k <;> simp [e,Ne.symm e]

theorem one (w v : Word) (p q : Bool) (h : letter w (slotAt j-1)=letter v (slotAt j-1)) :
    board w p q j=board v p q j := by rw [board,board,Gate.load,Gate.load,track,track,h]

theorem tail (w : Word) (p q : Bool) (h : j≤cut (w.length+1)) :
    board w p q j=Tag.start true j := by
  have l : w.length+1≤slotAt j := lower (by unfold cut at h;omega)
  rw [board,Gate.load,if_pos (by rw [cutoff] at h;omega),track,letter,
    List.getElem?_eq_none (show w.length≤slotAt j-1 by omega),field,op]
  simp only [Option.getD_none,ite_self,template,Bool.false_eq_true,if_false,Tag.start,Tag.beginAt,if_true]

theorem trial (g : Clear (stream w p q) k) (h : cut (k+1)<j) :
    board w p q j=model (letter (stream w p q) k) k p q j := by
  rw [board,model,Gate.load,Gate.load]
  split
  · have l : slotAt j≤k := upper (by unfold cut at h;omega)
    rw [track]
    by_cases u : slotAt j=k
    · rw [u]
      cases k <;> simp only [field,op,stream,letter,List.getElem?_cons_succ,Nat.add_sub_cancel,if_true]
    have z : cut k<j := by
      apply Decidable.byContradiction;intro a
      have d : k≤slotAt j := lower (by unfold cut at a;omega)
      omega
    rw [rightOf _ z]
    have e : op (letter w (slotAt j-1)) (slotAt j)=false := by
      by_cases b : slotAt j=0
      · rw [op,if_pos b]
      rw [op,if_neg b]
      have f := g (slotAt j) (by omega)
      cases t : slotAt j with
      | zero => contradiction
      | succ i => rw [t] at f;exact f
    rw [field,e,template,if_neg (by decide),Tag.start,Tag.beginAt,if_pos rfl]
  rfl

theorem localRun (g : Clear (stream w p q) k) (h : cut (k+1)<j-↑t) :
    run (board w p q) t j=run (model (letter (stream w p q) k) k p q) t j := by
  apply light_cone;intro i l _
  exact trial g (by omega)

def dataWidth (a d : Nat) (w : Word) := a+padding d w
def encode (a d : Nat) (l : 0<d) (y : Row) (f : Word → Bool → Bool → Row) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => y (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start w := -↑(dataWidth a d w)
  data w := List.ofFn fun i : Fin (2580+dataWidth a d w) =>
    f (w.drop 2) (letter w 0) (letter w 1) (-↑(dataWidth a d w)+↑i.val)

theorem west (l : 0<d) (h : Exterior (Tag.start true) a d) (w : Word) (p q : Bool) (i : Nat) :
    Tag.start true (-1-↑(a+i%d))=board w p q (-1-↑(dataWidth a d (p::q::w)+i)) := by
  obtain ⟨u,_,z⟩ := pad l (p::q::w)
  have b : -1-↑(dataWidth a d (p::q::w)+i)≤cut (w.length+1) := by
    rw [cutoff]
    unfold dataWidth;unfold need at u;simp only [List.length_cons] at u;omega
  have m : (padding d (p::q::w)+i)%d=i%d := by rw [←Nat.mod_add_mod,z,Nat.zero_add]
  rw [tail w p q b,dataWidth,Nat.add_assoc,←h.read l (padding d (p::q::w)+i),m]

theorem east (w : Word) (p q : Bool) (h : 2580≤j) : board w p q j=false := by
  rw [board,Gate.load,if_neg (by omega)]
  have z : ∀ p q,bits p q<2^30 := by decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (z p q) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem loaded (l : 0<d) (y : Row) (f : Word → Bool → Bool → Row) (w : Word) (p q : Bool)
    (h : ∀ i : Nat,y (-1-↑(a+i%d))=f w p q (-1-↑(dataWidth a d (p::q::w)+i)))
    (r : ∀ j,2580≤j → f w p q j=false) :
    (encode a d l y f).row (p::q::w)=f w p q := by
  funext j
  rw [Encoding.row]
  simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h,show (-1:Int)-↑(dataWidth a d (p::q::w)+
      (-↑(dataWidth a d (p::q::w))-j-1).toNat)=j by omega]
  split
  · rw [show -(↑(dataWidth a d (p::q::w)):Int)+↑(j- -↑(dataWidth a d (p::q::w))).toNat=j by omega]
    rw [show (p::q::w).drop 2=w by rfl,show letter (p::q::w) 0=p by rfl,show letter (p::q::w) 1=q by rfl]
  rw [r j (by omega)]
  simp [Period.read]

theorem common : ∃ e : Encoding,∃ c : Nat,∀ w p q,
    e.row (p::q::w)=board w p q ∧ (e.data (p::q::w)).length≤c+208611*w.length := by
  have r : Station.Repeats repeatN 0 1 := ⟨by decide,fun _ _ => rfl⟩
  obtain ⟨a,d,l,_,h⟩ := r.exterior
  refine ⟨encode (a+64012) d l (Tag.start true) board,a+d+545601,fun w p q =>
    ⟨loaded l _ _ w p q (west l (Tag.west h true) w p q) (fun _ g => east w p q g),?_⟩⟩
  rw [encode,List.length_ofFn]
  have g := (pad l (p::q::w)).2.1
  unfold dataWidth;unfold need at g;simp only [List.length_cons] at g;omega

end Rule30.ForwardLoom.Bobbin.Relay.Gate
