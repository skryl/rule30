import Rule30.Crossing.TargetsData
import Rule30.RoutingSync

/-!
A period-2961 left background. An explicit 142-cell prefix leads to
the repeating 14-tick instruction at the end of a finite bank tape.
An inverse calculation through a 28-tick instruction can change at
most one extra period of this background. The period and its phase
work for every choice and every length of the initialized tape.
-/
namespace Rule30.PhaseReader.Memory.Route.Banks
open Packet Plan.Packed Routing Strip

def ring : Nat := 0x1feadb9ac654e0e4b44db816d802bf06233e3406c9ccb409c72fe62a017a2b36921847cc14f004c69993edaf576a313e477d28d63ffbb33bf8f0c08e79ff56a98efaddc2e027520bdf2f98359f514c090fa18d2877f1d76150adf06a08a2537458a9cdd6fe94775fef7c43b8f59e031a12115ca0d92baffe3b27e5ed3c9062cf824c2736d015247535eb989fcb7a4619260340c5bae1ab053f3bcb0f34f01db58185b4e97f96743b1b8c07b5777e1250a895ade1f482f6a9a0044ee4068cb0e9c700a95769052233183caf8c20f0762a70adbb0fc8596af6480d2899acd20c558edbee8b66d73a29017b48a0108372468a7182d59f9da3d8a7f45001a4fc1e12e3fc5b3863fb3ce92c1aff4aea1476f03c85f597fd82b0b6451954c6e0e43cc8eb8c124a61664b978079cb24d46b044a88819fecd6fa52190be309575807791f056bcc9734c0d7a897c6fbaed623d06b388c49b5ccd244c83e679509fe0af6f753af8b6a6924116c9d28e5b7c184bed81ce28
def dock : Nat := 0x2790e669f73a608157724ab7aa137d81ce28
private def cuts : List Nat := [9, 20, 28, 35, 41, 68, 71, 75, 81, 84, 90, 98, 103, 113, 119, 135, 139, 153, 160, 165, 181, 207, 254, 257, 261, 267, 270, 276]

def ground : Row := fun i =>
  if i < -142 then ring.testBit ((i+142)%2961).toNat
  else dock.testBit (i+142).toNat

theorem periodic (i : Int) (hi : i < -142) : ground (i-2961) = ground i := by
  rw [ground,ground,if_pos (by omega),if_pos hi,
    show (i-2961+142)%2961 = (i+142)%2961 by omega]

private def sample := join 1 64 (ring >>> 2897) (join 1 2961 ring dock)

private theorem window : Has ground (-3167) 3181 sample := by
  have a : Has ground (-3167) 64 (ring >>> 2897) := by
    intro i hi
    rw [Nat.testBit_shiftRight,ground,if_pos (by omega),
      show ((-3167+(i:Int)+142)%2961).toNat=2897+i by omega]
  have b : Has ground (-3103) 2961 ring := by
    intro i hi
    rw [ground,if_pos (by omega),show ((-3103+(i:Int)+142)%2961).toNat=i by omega]
  have c : Has ground (-142) 156 dock := by
    intro i _
    rw [ground,if_neg (by omega),show (-142+(i:Int)+142).toNat=i by omega]
  exact a.append (b.append c)

private theorem early (i : Int) (lo : -3146 ≤ i) (hi : i < 0) :
    front ground 14 (i-21) = ground i := by
  have q := (window.after (m:=3146) 14 (by decide)).replace
    (m:=3146) (b:=sample >>> 21) (by decide) (by decide +kernel)
  have p := q (i+3146).toNat (by omega)
  rw [Nat.testBit_shiftRight,window _ (by omega),
    show -3167+↑(21+(i+3146).toNat)=i by omega,
    show -3167+↑(14:Nat)+↑(i+3146).toNat=i-21+↑(14:Nat) by omega] at p
  exact p.symm

private theorem late (i : Int) (lo : -3125 ≤ i) (hi : i < 0) :
    front ground 28 (i-42) = ground i := by
  have q := (window.after (m:=3125) 28 (by decide)).replace
    (m:=3125) (b:=sample >>> 42) (by decide) (by decide +kernel)
  have p := q (i+3125).toNat (by omega)
  rw [Nat.testBit_shiftRight,window _ (by omega),
    show -3167+↑(42+(i+3125).toNat)=i by omega,
    show -3167+↑(28:Nat)+↑(i+3125).toNat=i-42+↑(28:Nat) by omega] at p
  exact p.symm

private theorem repeated {t d : Nat} (small : 2*t ≤ d+14)
    (near : ∀ i : Int, -3125 ≤ i → i < 0 → front ground t (i-d) = ground i)
    (i : Int) (hi : i < 0) :
    front ground t (i-d) = ground i := by
  have ind (n : Nat) : ∀ j : Int, -n ≤ j → j < 0 → front ground t (j-d) = ground j := by
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro j lo hi
      by_cases e : -3125 ≤ j
      · exact near j e hi
      have old := ih (j+2961) (by omega) (by omega)
      have s := periodic (j+2961) (by omega)
      rw [show j+2961-2961=j by omega] at s
      rw [s,←old]
      let z := atSite ground (-2961)
      have h : front z t (j+2961-d) = front ground t (j+2961-d) := by
        apply light_cone
        intro k _ upper
        rw [show z k=ground (-2961+k) by rfl,show -2961+k=k-2961 by omega]
        exact periodic k (by omega)
      rw [show z=atSite ground (-2961) from rfl,Connect.local_eq,atSite,
        show -2961+(j+2961-d)=j-d by omega] at h
      exact h
  exact ind (-i).toNat i (by omega) hi

theorem cycle (i : Int) (hi : i < 0) : front ground 14 (i-21) = ground i :=
  repeated (t:=14) (d:=21) (by decide) (fun j lo hj => early j (by omega) hj) i hi

theorem twice (i : Int) (hi : i < 0) : front ground 28 (i-42) = ground i :=
  repeated (t:=28) (d:=42) (by decide) late i hi

def stop (n : Nat) : Int := -206-2961*n

private theorem segment (n : Nat) : Has ground (stop (n+1)) 3025 sample := by
  induction n with
  | zero => exact fun i hi => window i (by omega)
  | succ n ih =>
    intro i hi
    rw [show stop (n+1+1)+i=stop (n+1)+i-2961 by unfold stop; omega,
      periodic _ (by unfold stop;omega)]
    exact ih i hi

private theorem checked : Sync.test 3025 sample 0 2919 cuts = true := by decide +kernel

theorem shield {x : Row} {n : Nat}
    (h : Same (Switch.block.turn x) ground (stop n)) :
    Same x ground (stop (n+1)) := by
  have e : Sync.Strip (Sync.slide ground 28) (Sync.slide ground 28) (Sync.slide x 28)
      (stop (n+1)) (stop n-42) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    have a := twice (i+42) (by unfold stop at *;omega)
    have b := h (i+42) (by omega)
    rw [Connect.turn_eq,atSite] at b
    rw [show i+42-42=i by omega] at a
    change front x 28 (-42+(i+42))=_ at b
    rw [show -42+(i+42)=i by omega] at b
    exact a.trans b.symm
  rw [show stop n-42 = stop (n+1)+↑(2919:Nat) by unfold stop;omega] at e
  have p := Sync.check checked (segment n) (x:=ground) (y:=x) (l:=stop (n+1)) (by omega) e
  exact fun i hi => (p.same _ (by omega)).symm

end Rule30.PhaseReader.Memory.Route.Banks
