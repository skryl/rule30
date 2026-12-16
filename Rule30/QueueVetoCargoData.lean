import Rule30.QueueVetoCargoCode
import Rule30.QueueVetoWireProgram

/-! All the prescribed data sites are eastern to the
terminal signal. A common choice of symbols works for
the active and permanently quiet cases. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)

def dataRank (n i : Nat) := count n+4*i+3
def coord (n i : Nat) := ref.tap (dataRank n i)+↑(date n)-site n
def part (p : Word) : Word := pack p++[false,false]
def polarity (n : Nat) (p : Word) := Wire.binaryBias ref (count n) (part p)
def literal (n : Nat) := Wire.spell (polarity n)
def write (v : Word) := literal v.length [] v

theorem layout (p u : Word) (a b : Bool) :
    payload (p++a::u) b=part p++(a::false::payload u b) := by
  have h : pack (p++a::u)=pack p++pack (a::u) := by
    induction p with
    | nil => rfl
    | cons f p ih => simp only [List.cons_append,pack,ih,List.append_assoc]
  rw [payload,h,part,List.append_assoc,List.append_assoc]
  rfl

theorem before {n i : Nat} (h : i<n) : dataRank n i<rank n := by
  unfold rank size dataRank
  omega

theorem east {n i : Nat} (h : i<n) : terminalSite n<coord n i := by
  have g : pin n<ref.tap (dataRank n i) := ref.decreasing (before h)
  have u := physicalSite n
  change site n+terminalSite n=pin n-31+↑(date n)+31 at u
  unfold coord
  omega

theorem distinct {n i j : Nat} (h : i<j) : coord n j<coord n i := by
  have u : dataRank n i<dataRank n j := by unfold dataRank;omega
  have g := ref.decreasing u
  unfold coord
  omega

theorem readPhysical (p u : Word) (a b : Bool) :
    let w := p++a::u
    contact w b (coord w.length p.length)=(polarity w.length p ^^ a) := by
  let w := p++a::u
  have h : parse ref 6 (ref.row (finalAge w b)) (count w.length) (payload w b)=true := by
    rw [parse,ref.test,show ref.E=0 from rfl,Nat.zero_add,finalAge]
  rw [show payload w b=part p++(a::false::payload u b) from layout p u a b] at h
  have out := Wire.binary h
  have l : count w.length+(part p).length+1=dataRank w.length p.length := by
    simp only [part,List.length_append,packed,show [false,false].length=2 from rfl]
    unfold dataRank
    omega
  rw [l] at out
  have lt : p.length<w.length := by simp [w]
  have lo : pin w.length<ref.tap (dataRank w.length p.length) := ref.decreasing (before lt)
  rw [←carried w b _ lo,frame] at out
  dsimp only
  rw [contact,start,Copper.translate,coord,show site w.length+
      (ref.tap (dataRank w.length p.length)+↑(date w.length)-site w.length)=
      ref.tap (dataRank w.length p.length)+↑(date w.length) by omega]
  exact out

theorem atPosition (n : Nat) (b : Bool) (p v : Word) (l : p.length+v.length=n)
    (i : Nat) (h : i<v.length) :
    contact (p++literal n p v) b (coord n (p.length+i))=v[i] := by
  induction v generalizing p i with
  | nil => simp at h
  | cons x v ih =>
    let a := polarity n p ^^ x
    have q : literal n p (x::v)=a::literal n (p++[a]) v := rfl
    rw [q]
    rw [List.length_cons] at l
    cases i with
    | zero =>
      have z := readPhysical p (literal n (p++[a]) v) a b
      dsimp only at z
      rw [List.length_append,List.length_cons,show (literal n (p++[a]) v).length=v.length
        from Wire.length ..,l] at z
      rw [Nat.add_zero,z]
      exact (show ∀ q s : Bool,(q ^^ (q ^^ s))=s by decide) _ _
    | succ i =>
      have z := ih (p++[a]) (by simp only [List.length_append,List.length_singleton];omega)
        i (by simp at h;omega)
      rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
        show p.length+1+i=p.length+i.succ by omega] at z
      exact z

theorem written (v : Word) : (write v).length=v.length := Wire.length ..

theorem programmed (v : Word) (b : Bool) (i : Nat) (h : i<v.length) :
    contact (write v) b (coord v.length i)=v[i] := by
  simpa only [List.nil_append,List.length_nil,Nat.zero_add] using
    atPosition v.length b [] v (by simp) i h

end Rule30.QueueVeto.Cargo
