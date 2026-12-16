import Rule30.PentaVeilPrior
import Rule30.PentaVeilWalk

/-! The unary boot probes fit too. When the chosen command is a
singleton, the full adaptive reading starts at zero on the installed
row without prior knowledge of the input length. -/
namespace Rule30.Penta.Veil.Past
open Rotor.Front.Pair.Compass.Queue (Panel)
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
variable (q : Panel) (s k r : Nat)

variable (polarity : Bool)

theorem raw (u j : Nat) (l : j≤rank k) :
    q.after (localRow q s k r polarity) u (q.tap j)=q.after (q.stream s) u (q.tap j) := by
  have g : q.tap (rank k)≤q.tap j := by
    rcases Nat.eq_or_lt_of_le l with rfl|a
    · exact Int.le_refl _
    exact Int.le_of_lt (q.decreasing a)
  let z := q.tap j+↑(time q u)
  have b : pos q k r-↑(time q r)≤z-↑(time q u) := by unfold pos z;omega
  change run (localRow q s k r polarity) (time q u) z=run (q.stream s) (time q u) z
  rw [localRow,Beam.translate,show z - -shift q k r polarity=z+shift q k r polarity by omega]
  cases polarity <;> simp only [mounted,shift,Bool.false_eq_true,if_false,if_true]
  · exact Inverter.original (q.stream s) (time q r) (pos q k r) (time q u) z b
  exact Pin.original (q.stream s) (time q r) (pos q k r) (time q u) z b

def port (w : List Bool) := localRow q (Boot.seed q w) k r polarity

variable {q : Panel} {k i : Nat} {d : Bool} {p : CTS.Program} {w : List Bool}

theorem startRead (h : line p w k=[d]) (l : i<w.length) :
    Boot.request q (port q k r polarity w) (Boot.seek i)=Boot.last w.length i := by
  have g := total (p:=p) (w:=w) (Nat.zero_le k)
  rw [h,List.length_cons,List.length_nil] at g
  change 0+w.length≤k+(0+1) at g
  rw [←Boot.answer q w i l,Boot.request,Boot.request,Boot.offset,Boot.size_start,Nat.add_sub_cancel]
  exact raw q _ _ _ _ _ _ (by unfold Boot.ray rank;omega)

theorem boot (q : Panel) (h : line p w k=[d]) (l : i≤w.length) :
    Boot.walk p q (port q k r polarity w) i=Boot.walk p q (Boot.board q w) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Boot.walk,Boot.walk,ih (by omega),Boot.seek_step _ _ _ _ (by omega),
      Boot.step,Boot.step,if_pos (Boot.quiet i),if_pos (Boot.quiet i),
      startRead r polarity h (by omega),Boot.answer _ _ _ (by omega)]

theorem booted (q : Panel) (h : line p w k=[d]) (l : i≤k) :
    Boot.walk p q (port q k r polarity w) (w.length+i)=
      opening p q (port q k r polarity w) w.length i := by
  induction i with
  | zero =>
    rw [Nat.add_zero,boot r polarity q h (Nat.le_refl _),
      Boot.entrance p q w (reached h (Nat.zero_le k))]
    rfl
  | succ i ih =>
    have b := (Boot.hit p q w i (reached h (by omega))).2
    have a := (Boot.hit p q w i (reached h (by omega))).1
    rw [a] at b
    have e := (replay polarity (Boot.known q w) h (show i≤k by omega) r).1
    have l' : opening p q (port q k r polarity w) w.length i%8≠0 := by
      rw [port,e];exact b
    rw [←Nat.add_assoc,Boot.walk,ih (by omega),Boot.step,if_neg l',opening]

theorem zeroToSingleton (q : Panel) (h : line p w k=[d]) (l : i≤k) :
    let y := port q k r polarity w
    let t := Boot.walk p q y (w.length+i)
    t=slotTime p q w (Boot.seed q w) i ∧ head q y t=(line p w i).head?.getD false := by
  dsimp only
  rw [booted r polarity q h l]
  exact replay polarity (Boot.known q w) h l r

end Rule30.Penta.Veil.Past
