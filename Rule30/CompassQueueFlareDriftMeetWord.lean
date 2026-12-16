import Rule30.CompassQueueFlareDriftMeetForce

/-! Arbitrary literal input words. The first high crosses the moving reader and wins. A zero word is the original live periodic row. The installer does not look for the first high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t : Nat}

abbrev Word := List Bool
def slot (w : Word) (i : Nat) := w[i]?.getD false
def selected (w : Word) (p : Nat) :=
  0<p ∧ slot w (p-1)=true ∧ ∀i, i+1<p → slot w i=false

def enabled (w : Word) (j : Int) : Bool :=
  let k := (j-597).toNat/858
  decide (0<k ∧ j=pos k) && slot w (k-1)

def initial (w : Word) : Row := fun j => if enabled w j then false else bare j

def code : Encoding where
  left := Drift.west
  right := Drift.east
  start _ := 597
  data w := List.ofFn fun i : Fin (858*w.length+2) => initial w (597+↑i.val)

variable {w : Word} {j : Int}

theorem unpack (h : enabled w j=true) :
    ∃k,0<k ∧ j=pos k ∧ slot w (k-1)=true ∧ k≤w.length := by
  simp only [enabled,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,c⟩,b⟩ := h
  refine ⟨_,a,c,b,?_⟩
  apply Nat.le_of_not_gt
  intro r
  simp [slot,List.getElem?_eq_none (show w.length≤(j-597).toNat/858-1 by omega)] at b

theorem dataBit (w : Word) (i : Nat) : initial w (pos (i+1))=(!slot w i) := by
  have f : (pos (i+1)-597).toNat/858=i+1 := by unfold pos;omega
  have g : bare (pos (i+1))=true := by
    rw [bare,same (j:=63) (by unfold pos;omega)];decide
  simp only [initial,enabled,f,Nat.add_sub_cancel,decide_eq_true (show
    0<i+1 ∧ pos (i+1)=pos (i+1) by omega),Bool.true_and,g]
  cases slot w i <;> simp

theorem encoded (w : Word) : code.row w=initial w := by
  funext j
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    have c : enabled w j≠true := by
      intro h
      obtain ⟨k,g,r,_⟩ := unpack h
      unfold pos at r;omega
    simp only [initial,if_neg c,bare,Drift.west,Period.read,List.length_ofFn,
      List.get_eq_getElem,List.getElem_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (597:Int)+↑(j-597).toNat=j by omega]
  rename_i l
  rw [List.length_ofFn] at l
  have c : enabled w j≠true := by
    intro h
    obtain ⟨k,g,r,u,v⟩ := unpack h
    unfold pos at r;omega
  simp only [initial,if_neg c,bare,Drift.east,Period.read,List.length_ofFn,
    List.get_eq_getElem,List.getElem_ofFn]
  exact same (by omega)

theorem empty (h : ∀i,slot w i=false) : code.row w=bare := by
  rw [encoded]
  funext j
  simp [initial,enabled,h]

theorem send (h : selected w p) : Sent (code.row w) p := by
  rw [encoded]
  obtain ⟨v,b,c⟩ := h
  let y := fun j => if j<Mill.base (station p)+43 then bare j else initial w j
  have g : Mill.Socket.Open y (station p) := by
    intro j l
    rw [show y j=bare j by unfold y;rw [if_pos l]]
    exact (Mill.Socket.ready _).opened _ l
  refine ⟨y,g,?_⟩
  have u : Mill.Socket.rhs (station p)=pos p := basePos p
  have f : Mill.Socket.lhs (station p) false=pos p+1 := by
    rw [Mill.Socket.lhs,Mill.Socket.off,if_neg (by decide),←basePos];omega
  funext j
  rw [Mill.Socket.load,u,f]
  by_cases r : j=pos p
  · rw [r,if_neg (by omega),if_pos rfl]
    have m := dataBit w (p-1)
    rw [b,Nat.sub_add_cancel v] at m
    exact m
  by_cases l : j<Mill.base (station p)+43
  · have z : enabled w j≠true := by
      intro e
      obtain ⟨k,m,d,a,_⟩ := unpack e
      have t := basePos p
      have ik : k<p := by unfold pos at d r t;omega
      rw [c _ (by omega)] at a
      contradiction
    rw [initial,if_neg z,if_neg r,show y j=bare j by unfold y;rw [if_pos l]]
    split
    next e =>
      rw [e,bare,same (j:=64) (by unfold pos;omega)]
      decide
    rfl
  rw [if_neg (by rw [←basePos];omega),if_neg r,show y j=initial w j by unfold y;rw [if_neg l]]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
