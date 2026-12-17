import Rule30.BobbinWheelPreset

/-! A source test on a single generated page can change one of
the three populations permanently, by an unbounded amount. The
independent output plate cannot drive this change by itself. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false
set_option maxRecDepth 12000


def codeCount (k t : Nat) := List.replicate k true++List.replicate (t-k) false

theorem represented {k t : Nat} (g : k≤t) :
    (codeCount k t).length=t ∧ total (codeCount k t)=k := by
  rw [codeCount,List.length_append,List.length_replicate,List.length_replicate,Tally.combine,
    Tally.copiesTotal,Tally.copiesTotal]
  exact ⟨by omega,rfl⟩

def capacity (x : Word) (j n d : Nat) (v : Page) :=
  ∀k≤v.length,
    let u := line source x j
    let r := j+u.length
    let z := codeCount k v.length
    let w := update v z
    let patched := patch u (positions v) z
    (∃y,line source y j=patched) ∧
    ∀y,line source y j=patched →
      Tally.writes y j (positions v) z ∧ track y r (n+1) d w ∧
      (k≤d → second y r (n+1) d v.length k w) ∧
      ∀i,mass (rotate w (0+3*i))=ahead v ∧
         mass (rotate w (1+3*i))=further v ∧
         mass (rotate w (2+3*i))=k ∧
         (rotate w (3*i)).length=w.length+i*(ahead v+further v+k)

theorem ability {x : Word} {j n d : Nat} {v : Page} (g : alternative x j n d v) :
    capacity x j n d v := by
  intro k l
  obtain ⟨a,b⟩ := represented l
  obtain ⟨h,t⟩ := g _ a
  refine ⟨h,?_⟩
  intro y s
  obtain ⟨z,f,w⟩ := t _ s
  rw [b] at w
  refine ⟨z,f,w,?_⟩
  intro i
  have u := returned a i
  dsimp only at u
  rw [b] at u
  have p := many (update v (codeCount k v.length)) 0 i
  rw [Nat.zero_add,u.2.2.2] at p
  exact ⟨u.1,u.2.1,u.2.2.1,p⟩

theorem wide (n d : Nat) (v : Page) : n<(page n d v).length := by
  rw [page,List.length_append,length,scale]
  omega

variable (f : Word → Bool) (x : Word) (v : Tape)

theorem startLate (n : Nat) : n<atSweep f x v n := by
  induction n with
  | zero =>
    change 0<start f x v
    unfold start Trit.start Port.offset
    omega
  | succ n ih =>
    have p := wide n v.length (state v n)
    rw [calendar]
    omega

theorem growthTest (e : f x=false) (p : v≠[]) (h : Nat) :
    ∃n,let j := atSweep f x v n
       let u := state v n
       h<j ∧ h<Weft.time (device f v.length).task x (bits v) j ∧
       h<u.length ∧ capacity (seed f x v) j n v.length u := by
  let r := h+2*v.length+1
  have l : 2*v.length≤3*r/3 := by unfold r;omega
  have s : h<atSweep f x v (3*r) := Nat.lt_trans (by unfold r;omega) (startLate _ _ _ _)
  have z : 0<v.length := List.length_pos_iff.mpr p
  have w := Nat.le_mul_of_pos_right r z
  exact ⟨3*r,s,Nat.lt_of_lt_of_le s (Weft.elapsed _ _ _ e _),
    by rw [expands];unfold r at *;omega,ability (report f x v e l).2⟩

theorem suffix (n d : Nat) :
    ∃w,layer (strip d) n++layer group n=enc w := by
  rw [←layerAppend]
  exact Alphabet.coded _ _

theorem blocked (e : f x=false) (n : Nat) :
    let j := atSweep f x v n
    let q := state v n
    ∃w,line source (seed f x v) j=enc q++enc w ∧
      ∀a : Word,a.length=w.length → ∀y,
        line source y j=enc q++patch (enc w) (positions w) a →
          ∀k,protectedAt y j q k := by
  obtain ⟨w,g⟩ := suffix n v.length
  obtain ⟨a,t,_⟩ := stage f x v e n
  rw [page,bank,List.append_assoc,g] at t
  exact ⟨_,t,fun _ h _ z => replaced a h z⟩


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
