import Rule30.WatchHeadTwinPast

/-! Fixed periodic exteriors with a linear-size patch. The encoder
uses only input length and two literals of that length. During
the prefix a passive observer needs just the last one and the
window ending there to recover the source configuration. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
open Pulse (Word)

def origin (n : Nat) : Int := 1-155*↑n
def patch (n : Nat) (b : Key) :=
  List.ofFn fun i : Fin (70+145*n) => past (5*n) b (origin n+↑i.val)

def code : Encoding where
  left := Watched.Control.wall
  right := ⟨[false],by decide⟩
  start w := origin (w.length/4)
  data w := patch (w.length/4) (read w)

theorem placed (w : Word) : code.row w=past (5*(w.length/4)) (read w) := by
  let n := w.length/4
  let b := read w
  have lower (k : Nat) (v : Key) : Tail (past k v) (-31*↑k) := by
    have q := Sieve.Blocks.earlierWall (k:=k) (s:=0) (x:=past k v)
      (by rw [(rewound k v).1];exact wall v)
    simpa using q
  funext i
  rw [Encoding.row]
  change (if i<origin n then Watched.Control.wall.read (origin n-i-1).toNat
    else if h : (i-origin n).toNat<(patch n b).length
      then (patch n b).get ⟨_,h⟩
      else code.right.read ((i-origin n).toNat-(patch n b).length))=past (5*n) b i
  split
  · rename_i l
    rw [Watched.Control.wall_read,←lower (5*n) b]
    congr 1
    unfold origin at *
    omega
  rename_i l
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,
      show origin n+↑(i-origin n).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [show past (5*n) b i=false from (rewound (5*n) b).2 0 (by omega) i (by unfold origin at h;omega)]
  simp [code,Period.read]

theorem installation (n : Nat) (b : Key) : code.row (tape n b)=past (5*n) b := by
  rw [placed,length,copied,show (4*n+2)/4=n by omega]

theorem atLaunch (n : Nat) (b : Key) :
    run (code.row (tape n b)) (10*n)=start b := by
  rw [installation,show 10*n=2*(5*n) by omega,(rewound _ _).1]

theorem atStep (n j : Nat) (b : Key) (l : j≤5*n) :
    run (code.row (tape n b)) (2*j)=past (5*n-j) b := by
  rw [installation,remaining (show 5*n=j+(5*n-j) by omega)]

theorem command (n j : Nat) (b : Key) (l : j≤5*n) :
    let x := run (code.row (tape n b)) (2*j)
    ∃ r, Rightmost x Sieve.Blocks.blank r ∧ decode x r=
      iterateSource CTS.next (CTS.initial prog (tape n b)) j := by
  dsimp only
  rw [atStep n j b l,prefixRun n b j l]
  exact ⟨_,edge _ _,decoded (edge _ _)⟩

theorem injective {n m : Nat} {a b : Key}
    (e : code.row (tape n a)=code.row (tape m b)) : n=m ∧ a=b := by
  rw [installation,installation] at e
  have p := edge (5*n) a
  rw [e] at p
  have z := p.unique (edge (5*m) b)
  have h : n=m := by omega
  subst m
  have q := decoded (edge (5*n) a)
  rw [e,decoded p,ready,ready] at q
  have v := congrArg (fun s : CTS.Config prog => read s.tape) q
  change read (tape n b)=read (tape n a) at v
  rw [copied,copied] at v
  exact ⟨rfl,v.symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
