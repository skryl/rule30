import Rule30.WatchHeadSieveBefore

/-! Fixed periodic exteriors with a linear-size patch. The encoder
uses only input length and a fixed literal of that length. During
the prefix a passive observer needs just the last one and the bit
ten sites below it to recover the current source configuration. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
open Pulse (Word)

def origin (n : Nat) : Int := 1-744*↑n
def patch (n : Nat) (b : Bool) :=
  List.ofFn fun i : Fin (63+696*n) => past (3*n) b (origin n+↑i.val)

def code : Encoding where
  left := Watched.Control.wall
  right := ⟨[false],by decide⟩
  start w := origin (w.length/2)
  data w := patch (w.length/2) (read w)

theorem placed (w : Word) : code.row w=past (3*(w.length/2)) (read w) := by
  let n := w.length/2
  let b := read w
  funext i
  rw [Encoding.row]
  change (if i<origin n then Watched.Control.wall.read (origin n-i-1).toNat
    else if h : (i-origin n).toNat<(patch n b).length
      then (patch n b).get ⟨_,h⟩
      else code.right.read ((i-origin n).toNat-(patch n b).length))=past (3*n) b i
  split
  · rename_i l
    rw [Watched.Control.wall_read,←lower (3*n) b]
    congr 1
    unfold origin at *
    omega
  rename_i l
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,
      show origin n+↑(i-origin n).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [show past (3*n) b i=false from (rewound (3*n) b).2 0 (by omega) i (by unfold origin at h;omega)]
  simp [code,Period.read]

theorem installation (n : Nat) (b : Bool) : code.row (tape n b)=past (3*n) b := by
  rw [placed,length,loaded,show (2*n+1)/2=n by omega]

theorem atLaunch (n : Nat) (b : Bool) :
    run (code.row (tape n b)) (48*n)=start [b] := by
  rw [installation,show 48*n=16*(3*n) by omega,(rewound _ _).1]

theorem atStep (n j : Nat) (b : Bool) (l : j≤3*n) :
    run (code.row (tape n b)) (16*j)=past (3*n-j) b := by
  rw [installation,remaining (show 3*n=j+(3*n-j) by omega)]

theorem command (n j : Nat) (b : Bool) (l : j≤3*n) :
    let x := run (code.row (tape n b)) (16*j)
    ∃ r, Rightmost x blank r ∧ decode x r=
      iterateSource CTS.next (CTS.initial prog (tape n b)) j := by
  dsimp only
  rw [atStep n j b l,prefixRun n b j l]
  exact ⟨_,(edge _ _).1,decoded (edge _ _).1⟩

theorem injective {n m : Nat} {b c : Bool}
    (e : code.row (tape n b)=code.row (tape m c)) : n=m ∧ b=c := by
  rw [installation,installation] at e
  obtain ⟨p,q⟩ := edge (3*n) b
  rw [e] at p q
  have k := p.unique (edge (3*m) c).1
  have i : n=m := by omega
  subst m
  exact ⟨rfl,q.symm.trans (edge _ _).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
