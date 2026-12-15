import Rule30.ForwardLoomMemoryRoute

/-! Same input wiring, width, origin and periodic exteriors as Valve.
The closure is moved thirty-three ticks earlier. -/
namespace Rule30.ForwardLoom.Memory
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)
open Valve (probe At)

def limit (t : Nat) := 190+209*t

def modified (w : List Bool) := Valve.join (Relay.code.row w) (limit (w.length-1))

def code : Encoding where
  left := Valve.code.left
  right := Valve.code.right
  start := Valve.code.start
  data w := List.ofFn fun i : Fin (Valve.code.data w).length =>
    modified w (Valve.code.start w+↑i.val)

theorem width (w : List Bool) : (code.data w).length=(Valve.code.data w).length := by
  simp only [code,List.length_ofFn]

theorem placed (w : List Bool) : code.row w=modified w := by
  funext i
  rw [Encoding.row]
  simp only [code,List.get_eq_getElem,List.length_ofFn]
  split
  · rename_i h
    have g : Valve.code.row w i=Valve.code.left.read (Valve.code.start w-i-1).toNat := by
      rw [Encoding.row,if_pos h]
    rw [←g,Valve.western _ _ (by dsimp [Valve.code,Valve.origin,Valve.pad] at h;omega),
      modified,Valve.join,if_pos (by
        dsimp [Valve.code,Valve.origin,Valve.pad,Valve.delay] at h
        dsimp [Valve.ray,limit];omega)]
    have a : i<11-32*↑(Valve.delay (w.length-1)) := by
      dsimp [Valve.code,Valve.origin,Valve.pad] at h
      omega
    rw [Valve.below _ _ a,Valve.below _ _ (by dsimp [Valve.delay] at a;dsimp [limit];omega),
      Valve.plain,Valve.plain]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    dsimp [limit,Valve.delay]
    omega
  rename_i h
  split
  · rw [List.getElem_ofFn,show Valve.code.start w+↑(i-Valve.code.start w).toNat=i by omega]
  rename_i v
  have g : Valve.code.row w i=Valve.code.right.read
      ((i-Valve.code.start w).toNat-(Valve.code.data w).length) := by
    rw [Encoding.row,if_neg h,dif_neg v]
  have a : 9≤i := by
    rw [Valve.width] at v
    dsimp [Valve.code,Valve.origin] at *
    omega
  rw [←g,Valve.eastern _ _ a,modified,Valve.join,if_neg (by dsimp [Valve.ray,limit];omega)]

theorem orbit (m : Nat) (b : Bool) : code.row (tape m b)=initial m b := by
  rw [placed,modified,Relay.length,Nat.add_sub_cancel,show limit (depth m)=expiry m by
    have := total m;dsimp [limit,expiry];omega]
  rfl

theorem actual (m : Nat) : At (code.row (tape m true)) (179+209*depth m) := by
  rw [orbit,initial]
  exact Valve.precedence (Valve.raise (n:=10) (Valve.start m true)) (alignment m)
    (Valve.candidate m) (by have := total m;dsimp [Valve.date,expiry];omega)

theorem silent (m : Nat) : ¬probe.eventually (code.row (tape m false)) := by
  rw [orbit,initial,raw,Valve.heard (n:=10) (Valve.start m false) (alignment m)]
  rintro ⟨k,f,_⟩
  exact Relay.suppressed m ((Prefix.hears _).mpr ((Valve.start m false).heard.mpr ⟨k,f⟩))

theorem exact_halt (m : Nat) (b : Bool) :
    Halts CTS.next Relay.target.marked (Relay.start (tape m b)) ↔
    probe.eventually (code.row (tape m b)) := by
  rw [Valve.exact_halt,Valve.branches]
  cases b
  · exact ⟨fun g => by contradiction,fun g => False.elim (silent _ g)⟩
  exact ⟨fun _ => ⟨_,(actual m).1⟩,fun _ => rfl⟩

theorem result (m : Nat) :
    let x := code.row (tape m true)
    let y := run x (point m)
    (∀ j<index m, run x (11*j) 164=false ∧ run x (11*j) 165=true) ∧
    (run x (point m-1) 164=false ∧ run x (point m-1) 165=true) ∧
    (y 164=true ∧ y 165=true) ∧ At x (point m+300) ∧
    ¬probe.eventually (Copy.flip y 164) := by
  have e := indispensable m
  have u := write m true (index m) (by dsimp [index,depth];omega) (by omega)
  have z := actual m
  rw [orbit,show 179+209*depth m=point m+300 by have := total m;omega] at z
  rw [orbit]
  refine ⟨?_,⟨u.2.1,?_⟩,⟨e.2.1,e.2.2.1⟩,z,e.2.2.2⟩
  · intro j hj
    have r := (data m true j (by omega)).2
    rw [saved,if_neg (by omega)] at r
    exact r
  simpa only [saved,if_pos rfl] using u.2.2.1

end Rule30.ForwardLoom.Memory
