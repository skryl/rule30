import Rule30.RecurrentRereadLaunch

/-!
From the stored low cell to the first receiver and from that
physical gate output to the second. These separations are the
same for every layout. Each comparison flips only one site.
-/
namespace Rule30.Recurrent.Reread
open Append (Kind kind slotAt)

def reply (x : Row) := Ruler.frame x 1411
def send (x : Row) (k : Kind) (e : Bool) := Dual.mark (reply x) (point k) e
def second (x : Row) (k : Kind) (e : Bool) := Ruler.frame (send x k e) 416

theorem start_reply (x : Row) (k : Kind) (j : Int) :
    Ruler.frame (start x k) (tick k) j = reply x (j-19*(turns k:Int)) := by
  unfold start
  rw [Line.translated_right,← Ruler.add,(bounds k).2.2.2.2,reply]

theorem start_send (x : Row) (k : Kind) (e : Bool) :
    Dual.mark (Ruler.frame (start x k) (tick k)) (cell k) e =
      fun i => send x k e (i-19*(turns k:Int)) := by
  funext i
  cases e <;> simp [send,Dual.mark,toggle,point,start_reply]

theorem settle_reply (x : Row) (k : Kind) (e : Bool) (j : Int) :
    Ruler.frame (settled x k e) (tick k) j =
      Ruler.frame (Dual.mark (Ruler.frame x (tick k)) (cell k) e) 416 (j-608) := by
  have := bounds k
  rw [mark_right,Ruler.frame,Ruler.frame]
  unfold settled
  rw [translate,← run_add,translate]
  rw [show 416-tick k+tick k=416 by omega]
  unfold hit
  congr 1
  omega

theorem receive {x : Row} {k : Kind} {g : Bool} (h : Receiver (start x k) k g) (e : Bool) :
    reply x (point k) = g ∧ second x k e (point k-608) = (g ^^ e) := by
  have a := h.probe
  have b := probe (h.packet e)
  rw [start_reply] at a
  rw [settle_reply,start_send,Line.translated_right] at b
  rw [show ↑(cell k)-608-19*(turns k:Int) = point k-608 by unfold point;omega] at b
  exact ⟨a,b⟩

theorem local_read (ps : List Dual.Command) (a b : Bool) (i : Nat) (e f : Bool) :
    let k := kind ps.length i
    let y := output ps a b i
    let z := edit y k e
    reply z (point k) = (y (slotAt k false) ^^ e) ∧
    second z k f (point k-608) = (y (slotAt k false) ^^ e ^^ f) := by
  exact receive (launch ps a b i e) f

def Region (x y : Row) : Prop := ∀ j : Int, -5000 ≤ j → j ≤ 5000 → x j = y j

theorem transfer {x y : Row} (h : Region x y) (k : Kind) (e : Bool) :
    reply x (point k) = reply y (point k) ∧
    second x k e (point k-608) = second y k e (point k-608) := by
  have := bounds k
  have a (j : Int) (l : point k-608 ≤ j) (u : j ≤ point k+224) :
      reply x j = reply y j := by
    unfold reply Ruler.frame
    apply light_cone
    intro i lo hi
    exact h i (by omega) (by omega)
  refine ⟨a _ (by omega) (by omega),?_⟩
  unfold second Ruler.frame
  apply light_cone
  intro i lo hi
  have u := a i (by omega) (by omega)
  cases e <;> simp [send,Dual.mark,toggle,u]

theorem second_false (x : Row) (k : Kind) : second x k false = Ruler.frame x 1827 := by
  change Ruler.frame (Ruler.frame x 1411) 416 = _
  rw [← Ruler.add]

end Rule30.Recurrent.Reread
