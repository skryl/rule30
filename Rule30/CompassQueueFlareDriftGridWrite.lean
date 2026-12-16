import Rule30.CompassQueueFlareDriftGridSwapRun

/-! Literal active-low cells at 597+429k. An arbitrary suffix may contain other requests. The guard only needs ordinary background through the next 26 sites. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

abbrev Word := List Bool
def slot (w : Word) (k : Nat) := w[k]?.getD false
def request (w : Word) (j : Int) :=
  let k := (j-597).toNat/429
  decide (j=mark k) && slot w k
def input (w : Word) : Row := fun j => if request w j then false else bare j
def code : Encoding where
  left := Drift.west
  right := Drift.east
  start _ := 597
  data w := List.ofFn fun i : Fin (429*w.length+2) => input w (597+↑i.val)

def firstRequest (w : Word) (p : Nat) := slot w p=true ∧ ∀k<p,slot w k=false
variable {w : Word} {k : Nat} {a : Int}

theorem unpack (h : request w a=true) :
    ∃k,a=mark k ∧ slot w k=true ∧ k<w.length := by
  simp only [request,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨_,h.1,h.2,?_⟩
  apply Nat.lt_of_not_ge;intro u
  have q := h.2
  simp [slot,List.getElem?_eq_none (show w.length≤(a-597).toNat/429 by omega)] at q

theorem direct (w : Word) (k : Nat) : input w (mark k)=(!slot w k) := by
  have f : (mark k-597).toNat/429=k := by unfold mark shift;omega
  have g : bare (mark k)=true := by
    rw [bare,same (j:=63) (by unfold mark shift;omega)];decide
  simp only [input,request,f,g]
  cases slot w k <;> simp

theorem encoded (w : Word) : code.row w=input w := by
  funext a
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    have c : request w a≠true := by
      intro h
      obtain ⟨k,f,_⟩ := unpack h
      unfold mark shift at f;omega
    simp only [input,if_neg c,bare,Drift.west,Period.read,List.length_ofFn,
      List.get_eq_getElem,List.getElem_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (597:Int)+↑(a-597).toNat=a by omega]
  rename_i l
  rw [List.length_ofFn] at l
  have c : request w a≠true := by
    intro h
    obtain ⟨k,f,_,v⟩ := unpack h
    unfold mark shift at f;omega
  simp only [input,if_neg c,bare,Drift.east,Period.read,List.length_ofFn,
    List.get_eq_getElem,List.getElem_ofFn]
  exact same (by omega)

theorem quiet (h : ∀k,slot w k=false) : code.row w=bare := by
  rw [encoded]
  funext j
  simp [input,request,h]

theorem sender (h : firstRequest w p) : drive (code.row w) p := by
  rw [encoded]
  let y := fun j => if j<624 then bare j else input w (j+shift p)
  have g : Mill.Socket.Open y (Meet.station 0) := by
    intro j l
    change j<624 at l
    rw [show y j=bare j by unfold y;rw [if_pos l]]
    exact (Mill.Socket.ready _).opened _ l
  refine ⟨y,g,?_⟩
  funext a
  rw [Mill.Socket.load,slide,show Mill.Socket.rhs (Meet.station 0)=597 by decide,
    show Mill.Socket.lhs (Meet.station 0) false=598 by decide]
  by_cases r : a=597
  · rw [r,if_neg (by decide),if_pos rfl]
    exact (direct w p).trans (by rw [h.1])
  by_cases l : a<624
  · have c : request w (a+shift p)≠true := by
      intro b
      obtain ⟨k,z,v,_⟩ := unpack b
      have u : k<p := by unfold mark shift at z;omega
      rw [h.2 _ u] at v
      contradiction
    rw [input,if_neg c,if_neg r,show y a=bare a by unfold y;rw [if_pos l]]
    split
    next e =>
      rw [e,bare,same (j:=64) (by unfold shift;omega)]
      decide
    rw [bare,bare]
    exact same (by unfold shift;omega)
  rw [if_neg (by omega),if_neg r,show y a=input w (a+shift p) by unfold y;rw [if_neg l]]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
