import Rule30.ForwardLoomPromotion

/-!
The existing finite Relay patch and both of its exteriors are retained.
The only addition is a western strip determined by input length.
-/
namespace Rule30.ForwardLoom.Valve
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)

def pad (t : Nat) := 143*(delay t/4+1)
def origin (t : Nat) : Int := 9-↑(pad t)

def low (t : Nat) :=
  List.ofFn (fun i : Fin (pad t) => west (delay t) (origin t+↑i.val))

def code : Encoding where
  left := Relay.code.left
  right := Relay.code.right
  start w := origin (w.length-1)
  data w := low (w.length-1) ++ Relay.code.data w

theorem width (w : List Bool) :
    (code.data w).length=pad (w.length-1)+Relay.size (w.length-1) := by
  simp only [code,low,Relay.code,List.length_append,List.length_ofFn]

private theorem plate (t : Nat) (i : Int) (hi : i<origin t) :
    Relay.code.left.read (origin t-i-1).toNat=west (delay t) i := by
  rw [below _ _ (by dsimp [origin,pad] at hi;omega),plain]
  simp only [Relay.code,Rounds.left,Period.read,List.get_eq_getElem,
    List.length_ofFn,List.getElem_ofFn]
  apply same
  dsimp [origin,pad,delay] at *
  omega

theorem western (w : List Bool) (i : Int) (hi : i<9) :
    code.row w i=west (delay (w.length-1)) i := by
  rw [Encoding.row]
  by_cases l : i<origin (w.length-1)
  · rw [if_pos (show i<code.start w from l)]
    exact plate _ _ l
  rw [if_neg (show ¬i<code.start w from l)]
  simp only [code,List.length_append,low,List.length_ofFn,List.get_eq_getElem]
  dsimp [origin] at *
  rw [dif_pos (by omega),List.getElem_append_left (by rw [List.length_ofFn];omega),
    List.getElem_ofFn]
  dsimp only
  congr 1
  omega

theorem eastern (w : List Bool) (i : Int) (hi : 9≤i) :
    code.row w i=Relay.code.row w i := by
  rw [Encoding.row,Encoding.row]
  simp only [code,origin,Relay.code,site,List.length_append,low,List.length_ofFn,
    List.get_eq_getElem]
  rw [if_neg (by omega),if_neg (by omega)]
  split
  · rw [dif_pos (by omega),List.getElem_append_right (by rw [List.length_ofFn];omega)]
    simp only [List.getElem_ofFn,List.length_ofFn]
    exact congrArg (Relay.install (w.length-1) (Relay.wire w)) (by omega)
  rw [dif_neg (by omega)]
  congr 1
  omega

theorem placed (m : Nat) (b : Bool) : code.row (tape m b)=initial m b := by
  funext i
  rw [initial,join]
  by_cases hi : i<9
  · rw [western _ _ hi,Relay.length,Nat.add_sub_cancel]
    split
    · rfl
    rw [common _ _ (by omega),plain,(start m b).1 _ (by dsimp [site];omega)]
    apply same
    dsimp [site,delay]
    omega
  rw [if_neg (by dsimp [ray,delay];omega)]
  exact eastern _ _ (by omega)

theorem branches (m : Nat) (b : Bool) :
    Prefix.alarm.eventually (code.row (tape m b)) ↔ b=true := by
  rw [placed,Prefix.hears]
  cases b
  · exact ⟨fun f => False.elim (closedLoop m f),fun f => by contradiction⟩
  exact ⟨fun _ => rfl,fun _ => (hit m).rings⟩

theorem exact_halt (m : Nat) (b : Bool) :
    Halts CTS.next Relay.target.marked (Relay.start (tape m b)) ↔
    Prefix.alarm.eventually (code.row (tape m b)) := by
  rw [branches]
  cases b
  · exact ⟨fun ⟨u,h⟩ => False.elim ((Relay.endless m u).2 h),fun h => by contradiction⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,(Relay.generated m).2.1⟩⟩

theorem removal (m : Nat) :
    let y := run (code.row (tape m true)) (depth m+12)
    let i := headSite (depth m)
    y i=false ∧ first y (193+208*depth m) ∧
    ¬Prefix.alarm.eventually (Copy.flip y i) := by
  rw [placed]
  refine ⟨(edge m true).2,?_,?_⟩
  · have h := hit m
    rw [show 205+209*depth m=depth m+12+(193+208*depth m) by omega] at h
    exact ⟨by rw [←run_add];exact h.1,fun j hj => by rw [←run_add];exact h.2 _ (by omega)⟩
  rw [Prefix.hears]
  exact indispensable m

end Rule30.ForwardLoom.Valve
